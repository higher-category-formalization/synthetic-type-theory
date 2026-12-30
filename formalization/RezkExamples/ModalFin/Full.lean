import ModalFin.Discrete

/-!
# Cutting down objects and retaining every cell on them

A predicate on the flat part is stable in the vertical direction. Its
right extension asks for a witness at each horizontal vertex. This
implements the object restriction in GWB, Definition 7.5.
-/
namespace ModalFin.Ctx
open Stage
universe u v w

variable {X : Ctx.{u}} {Y : Ctx.{v}} {Z : Ctx.{w}}

structure Pred (X : Ctx.{u}) where
  holds : (i : Stage) → X.cell i → Prop
  stable : ∀ {i j} (a : Arr i j) {x : X.cell j}, holds j x → holds i (X.res a x)

namespace Pred

theorem ext {P Q : Pred X} (h : P.holds = Q.holds) : P = Q := by
  cases P; cases Q
  cases h; rfl

def pull (P : Pred Y) (f : Sub X Y) : Pred X where
  holds i x := P.holds i (f.app i x)
  stable {_ _} a {_} h := by rw [← f.natural]; exact P.stable a h

def Valid (P : Pred X) := ∀ i x, P.holds i x

/-- The comprehension is a genuine subobject in both simplicial directions. -/
abbrev cut (P : Pred X) : Ctx.{u} where
  cell i := {x : X.cell i // P.holds i x}
  res a x := ⟨X.res a x.val, P.stable a x.property⟩
  id_res _ := Subtype.ext (X.id_res _)
  comp_res _ _ _ := Subtype.ext (X.comp_res _ _ _)

def forget (P : Pred X) : Sub P.cut X := ⟨fun _ x => x.val, fun _ _ => rfl⟩

def lift (P : Pred Y) (f : Sub X Y) (h : (P.pull f).Valid) : Sub X P.cut :=
  ⟨fun i x => ⟨f.app i x, h i x⟩, fun a x => Subtype.ext (f.natural a x)⟩

theorem lift_unique (P : Pred Y) (f : Sub X Y) (h : (P.pull f).Valid)
    (g : Sub X P.cut) (hg : g.thenSub P.forget = f) : P.lift f h = g :=
  Sub.ext fun i x => Subtype.ext (congrArg (fun k => k.app i x) hg.symm)

theorem pull_comp (P : Pred Z) (f : Sub X Y) (g : Sub Y Z) :
    (P.pull g).pull f = P.pull (f.thenSub g) := rfl

theorem lift_pull (P : Pred Z) (g : Sub Y Z) (h : (P.pull g).Valid) (f : Sub X Y) :
    f.thenSub (P.lift g h) = P.lift (f.thenSub g) (fun i x => h i (f.app i x)) := rfl

/-- A dependent version of sharp, restricted to proof-irrelevant families. -/
def byVertices (P : Pred X.flat) : Pred X where
  holds i x := ∀ r : V i.h, P.holds i.zero (X.res (vertex i r) x)
  stable {i j} a {x} h r := by
    have p := P.stable a.zero (h (a.h.atV r))
    change P.holds i.zero (X.res a.zero (X.res _ x)) at p
    rw [X.comp_res] at p
    rw [X.comp_res]
    exact p

/-- Dependent transposition in context, for propositions. -/
theorem byVertices_iff (P : Pred Y.flat) (f : Sub X Y) :
    ((byVertices P).pull f).Valid ↔ (P.pull f.flatMap).Valid := by
  constructor
  · intro h i x
    have v := h i.zero x 0
    change P.holds i.zero (Y.res (vertex i.zero 0) (f.app _ _)) at v
    rw [at_zero, Y.id_res] at v
    have s := P.stable (erase i) v
    change P.holds i (Y.res (ident i.zero) _) at s
    rw [Y.id_res] at s
    exact s
  · intro h i x r
    change P.holds i.zero (Y.res (vertex i r) (f.app i x))
    rw [f.natural]
    exact h i.zero (X.res (vertex i r) x)

/-- Substitution stability of the dependent sharp operation. -/
theorem byVertices_pull (P : Pred Y.flat) (f : Sub X Y) :
    (byVertices P).pull f = byVertices (P.pull f.flatMap) := by
  suffices h : ((byVertices P).pull f).holds = (byVertices (P.pull f.flatMap)).holds by
    exact Pred.ext h
  funext i x
  change (∀ r, P.holds i.zero (Y.res (vertex i r) (f.app i x))) =
    (∀ r, P.holds i.zero (f.app _ (X.res (vertex i r) x)))
  simp only [f.natural]

/-- A horizontal cell with a prescribed vertical family of vertices. -/
abbrev Fixed (X : Ctx.{u}) (i : Stage) (v : V i.h → X.cell i.zero) :=
  {x : X.cell i // ∀ r, X.res (vertex i r) x = v r}

def mark (P : Pred X.flat) (i : Stage) (x : X.cell i.zero) (h : P.holds i.zero x) :
    (byVertices P).cut.cell i.zero :=
  ⟨x, fun r => by
    change P.holds i.zero (X.res (vertex i.zero r) x)
    rw [at_zero, X.id_res]
    exact h⟩

/-- The projection is bijective on *all* fixed-vertex cells, in particular
on edges with two fixed endpoints. The comparison itself is projection. -/
def full (P : Pred X.flat) (i : Stage) (v : V i.h → X.cell i.zero)
    (h : ∀ r, P.holds i.zero (v r)) :
    Iso (Fixed (byVertices P).cut i (fun r => mark P i (v r) (h r))) (Fixed X i v) where
  toFun c := ⟨c.val.val, fun r => congrArg Subtype.val (c.property r)⟩
  invFun c := ⟨⟨c.val, fun r => by rw [c.property]; exact h r⟩,
    fun r => Subtype.ext (c.property r)⟩
  left _ := rfl
  right _ := rfl

theorem edge {i : Stage} (e : i.h = 1) (P : Pred X.flat) (x : X.cell i) :
    (byVertices P).holds i x ↔
    P.holds i.zero (X.res (vertex i ⟨0, by omega⟩) x) ∧
    P.holds i.zero (X.res (vertex i ⟨1, by omega⟩) x) := by
  cases i with
  | mk n m =>
    change n = 1 at e
    subst n
    exact Fin.forall_fin_two

end Pred
end ModalFin.Ctx
