import ModalFin.Diagram

/-!
# Requiring one fixed object on an entire diagram

The obstruction occurs even when the prescribed identifications are
natural isomorphisms and witnesses are truncated to mere existence.
-/
namespace ModalFin.Cat
open Stage
universe u v

variable {C : Cat.{u,v}} {i j : Stage}

structure Trivial (D : C.Grid i) (x : C.Obj) where
  leg : ∀ a, C.Hom x (D.obj a)
  inv : ∀ a, Inverse (C := C) (leg a)
  natural : ∀ a b (p : a.1 ≤ b.1), C.seq (leg a) (D.map a b p) = leg b

namespace Trivial

variable {D : C.Grid i} {x : C.Obj} (t : Trivial D x)

def pull (t : Trivial D x) (f : Arr j i) : Trivial (D.pull f) x where
  leg a := t.leg (f.index a)
  inv a := t.inv (f.index a)
  natural _ _ _ := t.natural _ _ _

def inverse (t : Trivial D x) (a b : Index i) (p : a.1 ≤ b.1) :
    Inverse (C := C) (D.map a b p) where
  back := C.seq (t.inv b).back (t.leg a)
  left := by
    have eq : D.map a b p = C.seq (t.inv a).back (t.leg b) := by
      rw [← t.natural a b p, ← C.assoc, (t.inv a).right, C.left]
    rw [eq, C.assoc, ← C.assoc (t.leg b), (t.inv b).left, C.left, (t.inv a).right]
  right := by rw [C.assoc, t.natural, (t.inv b).right]

end Trivial

def naive (C : Cat.{u,v}) (P : C.Obj → Prop) : C.nerve.Pred where
  holds _ D := ∃ x, P x ∧ Nonempty (Trivial D x)
  stable {_ _} a {_} h := by
    obtain ⟨x, hx, ⟨t⟩⟩ := h
    exact ⟨x, hx, ⟨t.pull a⟩⟩

theorem naive_inverse {P : C.Obj → Prop} (D : C.Grid i)
    (h : (C.naive P).holds i D) (a b : Index i) (p : a.1 ≤ b.1) :
    Nonempty (Inverse (C := C) (D.map a b p)) := by
  obtain ⟨_, _, ⟨t⟩⟩ := h
  exact ⟨t.inverse a b p⟩

theorem edge_naive_inverse {x y : C.Obj} (f : C.Hom x y) (P : C.Obj → Prop)
    (h : (C.naive P).holds _ (Grid.edge (C := C) x y f)) :
    Nonempty (Inverse (C := C) f) :=
  naive_inverse (Grid.edge (C := C) x y f) h (0,0) (1,0) (by decide)

theorem edge_full {x y : C.Obj} (f : C.Hom x y) (P : C.Obj → Prop)
    (hx : P x) (hy : P y) :
    (C.selected P).holds _ (Grid.edge (C := C) x y f) := by
  exact (Ctx.Pred.edge rfl _ _).mpr ⟨fun _ => hx, fun _ => hy⟩

def Invariant (P : C.Obj → Prop) :=
  ∀ {x y} (f : C.Hom x y), Inverse (C := C) f → P x → P y

/-- The naive test is the object test *plus invertibility everywhere*.
There are canonical comparison arrows from (0,0) to each vertex. -/
theorem naive_iff {P : C.Obj → Prop} (hp : Invariant (C := C) P) (D : C.Grid i) :
    (C.naive P).holds _ D ↔
      (C.selected P).holds _ D ∧
      Nonempty (∀ a b (p : a.1 ≤ b.1), Inverse (C := C) (D.map a b p)) := by
  constructor
  · rintro ⟨x, hx, ⟨t⟩⟩
    exact ⟨(selected_iff _ _).mpr fun a => hp (t.leg a) (t.inv a) hx, ⟨t.inverse⟩⟩
  · rintro ⟨obj, ⟨inv⟩⟩
    let o : Index i := (0,0)
    have start : ∀ a : Index i, o.1 ≤ a.1 := fun _ => Fin.zero_le _
    exact ⟨D.obj o, (selected_iff _ _).mp obj o,
      ⟨⟨fun a => D.map o a (start a), fun a => inv o a _, fun _ _ _ => D.mul _ _ _ _ _⟩⟩⟩

end ModalFin.Cat
