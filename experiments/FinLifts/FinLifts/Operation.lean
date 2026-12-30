import FinLifts.Lifts

/-! # Ordinary operation sets and arbitrary choices of projection lifts -/

namespace RSTT.FinLifts
open CategoryTheory HigherToposTheory HigherToposTheory.NerveSimplices
open ClassifyingDiagram.FinGeometry Simplicial.Transfer.FinStar

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {q : Prop} {A : Type} [AddCommGroup A]
variable {X Y : ListObj q A}

/-- All choices of cocartesian lifts of the standard inert projections.
The targets have arity one. The decorations are unrestricted. -/
structure Projections (Y : ListObj q A) where
  output : Fin Y.arity → Colors 1
  leg : ∀ i, Y ⟶ (⟨1,output i⟩ : ListObj q A)
  base : ∀ i, (leg i).base = projection i
  cocart : ∀ i, IsCocartesianEdge (p q A) (edge (leg i))

namespace Projections

def standard (Y : ListObj q A) : Projections Y where
  output i := (atOne Y i).color
  leg i := proj Y i
  base _ := rfl
  cocart := projection_lifts Y

variable (L : Projections Y)

abbrev target (i : Fin Y.arity) : ListObj q A := ⟨1,L.output i⟩

theorem forced (i : Fin Y.arity) :
    (atOne Y i).color = L.output i := by
  have h := (RSTT.FinLifts.cocart _).1 (L.cocart i)
  rw [L.base i] at h
  exact h

theorem label (u : X ⟶ Y) (i : Fin Y.arity) :
    (u ≫ L.leg i).label 0 = u.label i + (L.leg i).label 0 := by
  change push (L.leg i).base u.label 0 + (L.leg i).label 0 = _
  rw [L.base, projection_action]

abbrev Ops (X Y : ListObj q A) (f : Based X.arity Y.arity) :=
  { u : X ⟶ Y // u.base = f }

variable (X) (f : Based X.arity Y.arity)

abbrev Piece (i : Fin Y.arity) := Ops X (L.target i) (f.seq (projection i))

def split (u : Ops X Y f) (i : Fin Y.arity) : L.Piece X f i :=
  ⟨u.val ≫ L.leg i, by
    change u.val.base.seq (L.leg i).base = _
    rw [u.property,L.base]⟩

def glue (t : ∀ i, L.Piece X f i) : Ops X Y f := by
  have h : Allowed q f := by
    apply (allowed_iff _ _).2
    intro i
    exact (t i).property ▸ (t i).val.allowed
  have b : push f X.color ≤ Y.color := by
    apply (bound_iff _ _ _).2
    intro i
    rw [L.forced]
    have ht := (t i).val.bound
    rw [(t i).property] at ht
    exact ht
  exact ⟨(⟨f,fun i => (t i).val.label 0 - (L.leg i).label 0,h,b⟩ : Op X Y), rfl⟩

/-- The forward map is simultaneous postcomposition. It works for every
pointed map f, with no admissibility or nonemptiness assumption. -/
def operations : Ops X Y f ≃ (∀ i, L.Piece X f i) where
  toFun := L.split X f
  invFun := L.glue X f
  left_inv u := by
    apply Subtype.ext
    apply Op.ext u.property.symm
    funext i
    change (u.val ≫ L.leg i).label 0 - (L.leg i).label 0 = _
    rw [L.label, add_sub_cancel_right]
  right_inv t := by
    funext i
    apply Subtype.ext
    apply Op.ext (((L.split X f _ i).property).trans (t i).property.symm)
    funext j
    have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    change ((L.glue X f t).val ≫ L.leg i).label 0 = _
    rw [L.label]
    exact sub_add_cancel _ _

end Projections
end
end RSTT.FinLifts
