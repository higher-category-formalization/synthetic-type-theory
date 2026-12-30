import ModalFin.Adjunction

/-!
# Horizontal interval tests in bisimplicial sets
-/
namespace ModalFin.Ctx
open Stage
universe u v w

variable {X : Ctx.{u}} {Y : Ctx.{v}} {Z : Ctx.{w}}

abbrev lines (X : Ctx.{u}) := X.prod interval

def fst (X : Ctx.{u}) : Sub X.lines X := ⟨fun _ x => x.1, fun _ _ => rfl⟩

def endpoint (X : Ctx.{u}) (b : V 1) : Sub X X.lines :=
  ⟨fun _ x => (x, Ord.const b), fun _ _ => rfl⟩

def repeatAt (f : Sub X Y) : Sub X.lines Y := X.fst.thenSub f

def start (f : Sub X.lines Y) : Sub X Y := (X.endpoint 0).thenSub f

/-- Any endpoint on a line in the horizontal direction has the same image
in a flat target. Keep every vertical simplex as a parameter. -/
theorem vertex_value (f : Sub X.lines Y.flat) (i : Stage) (x : X.cell i.zero) (r : V 1) :
    f.app i.zero (x, Ord.const r) =
    f.app ⟨1, i.v⟩ (X.res (erase _) x, Ord.id 1) := by
  have p := f.natural (vertex ⟨1, i.v⟩ r) (X.res (erase _) x, Ord.id 1)
  change Y.res (ident i.zero) _ = f.app i.zero
    (X.res _ (X.res _ x), Ord.const r) at p
  rw [Y.id_res, X.comp_res] at p
  change _ = f.app i.zero (X.res (vertex i.zero 0) x, Ord.const r) at p
  rw [at_zero, X.id_res] at p
  exact p.symm

theorem line_value (f : Sub X.lines Y.flat) (i : Stage) (x : X.cell i)
    (a : Ord i.h 1) :
    f.app i (x, a) = f.app i.zero (X.res (vertex i 0) x, Ord.const (a.atV 0)) := by
  have p := f.natural (vertex i 0) (x, a)
  change Y.res (ident i.zero) _ = f.app i.zero (_, _) at p
  rw [Y.id_res] at p
  exact p

theorem line_unique (f : Sub X.lines Y.flat) : repeatAt (start f) = f := by
  apply Sub.ext; intro i p
  change f.app i (p.1, Ord.const 0) = f.app i (p.1, p.2)
  rw [line_value, line_value f i _ p.2, vertex_value, vertex_value]

def flatNull (X : Ctx.{u}) (Y : Ctx.{v}) :
    Iso (Sub X Y.flat) (Sub X.lines Y.flat) :=
  ⟨repeatAt, start, fun _ => rfl, line_unique⟩

/-- The construction works uniformly on all externally given sets. -/
def constNull (X : Ctx.{u}) (A : Type v) :
    Iso (Sub X (const A)) (Sub X.lines (const A)) := flatNull X (const A)

theorem bool_null (f : Sub X.lines (const Bool)) : repeatAt (start f) = f :=
  (constNull X Bool).right f

theorem nat_null (f : Sub X.lines (const Nat)) : repeatAt (start f) = f :=
  (constNull X Nat).right f

/-- External vertices of the interval. -/
def flatInterval (i : Stage) : Iso (interval.flat.cell i) Bool where
  toFun r := if r.atV 0 = 0 then false else true
  invFun b := if b then Ord.const 1 else Ord.const 0
  left r := by
    apply Ord.ext; intro j
    have e : j = 0 := by
      change Fin 1 at j
      exact (Fin.zero_eq_mk.mpr (by omega)).symm
    rw [e]
    by_cases h : r.atV 0 = 0
    · rw [ite_eq_left h]; exact h.symm
    · rw [ite_eq_right h]
      change (1 : Fin 2) = r.atV 0
      exact (show ∀ n : Fin 2, n ≠ 0 → 1 = n by decide) _ h
  right b := by cases b <;> rfl

theorem flatInterval_res {i j : Stage} (a : Arr i j) (p : interval.flat.cell j) :
    (flatInterval i).toFun (interval.flat.res a p) = (flatInterval j).toFun p := rfl

end ModalFin.Ctx
