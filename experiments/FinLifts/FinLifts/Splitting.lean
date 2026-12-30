import FinLifts.Mapping
import FinLifts.Operation

/-! # The mapping-space product of HA 2.1.1.10(2) for both nerves -/

namespace RSTT.FinLifts.Projections
open CategoryTheory Limits HigherToposTheory
open ClassifyingDiagram.FinGeometry Simplicial.Transfer.FinStar

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000

variable {q : Prop} {A : Type} [AddCommGroup A] {Y : ListObj q A}
    (L : Projections Y) (X : ListObj q A) (f : Based X.arity Y.arity)

abbrev Space (X Y : ListObj q A) (f : Based X.arity Y.arity) :=
  Mapping.Fiber (forget q A) X Y f

abbrev Part (i : Fin Y.arity) := Space X (L.target i) (f.seq (projection i))

def project (i : Fin Y.arity) : Space X Y f ⟶ L.Part X f i :=
  Mapping.post (P := forget q A) (X := X) (Y := Y) (Z := L.target i) (g := projection i)
    f (L.leg i) (L.base i)

/-- On every simplex the chosen maps genuinely postcompose with the legs,
even when the chosen lifts use nonzero decorations. -/
theorem project_app (n : SimplexCategoryᵒᵖ) (s : (Space X Y f).obj n) (i : Fin Y.arity) :
    Mapping.decode (forget q A) X (L.target i) (f.seq (projection i)) n
      ((L.project X f i).app n s) =
    L.split X f (Mapping.decode (forget q A) X Y f n s) i :=
  Subtype.ext (Mapping.post_app (P := forget q A) (X := X) (Y := Y) (Z := L.target i) (g := projection i)
    f (L.leg i) (L.base i) n s)

def splitDegree (n : SimplexCategoryᵒᵖ) :
    (Space X Y f).obj n ≃ (∀ i, (L.Part X f i).obj n) :=
  (Mapping.decode (forget q A) X Y f n).trans ((L.operations X f).trans
    (Equiv.piCongrRight (fun i =>
      (Mapping.decode (forget q A) X (L.target i) (f.seq (projection i)) n).symm)))

theorem splitDegree_apply (n : SimplexCategoryᵒᵖ) (s : (Space X Y f).obj n) (i : Fin Y.arity) :
    L.splitDegree X f n s i = (L.project X f i).app n s := by
  apply (Mapping.decode (forget q A) X (L.target i) (f.seq (projection i)) n).injective
  rw [L.project_app]
  exact (Mapping.decode (forget q A) X (L.target i) (f.seq (projection i)) n).apply_symm_apply
    (L.split X f (Mapping.decode (forget q A) X Y f n s) i)

def limit : IsLimit (Fan.mk (Space X Y f) (L.project X f)) :=
  Mapping.asProduct (L.project X f) (L.splitDegree X f) (L.splitDegree_apply X f)

/-- The map of HA 2.1.1.10(2) is an isomorphism of simplicial sets. -/
def decomposition : Space X Y f ≅ ∏ᶜ L.Part X f :=
  IsLimit.conePointUniqueUpToIso (L.limit X f) (Limits.limit.isLimit (Discrete.functor (L.Part X f)))

theorem decomposition_π (i : Fin Y.arity) :
    (L.decomposition X f).hom ≫ Pi.π (L.Part X f) i = L.project X f i :=
  IsLimit.conePointUniqueUpToIso_hom_comp (L.limit X f) (Limits.limit.isLimit (Discrete.functor (L.Part X f))) ⟨i⟩

end
end RSTT.FinLifts.Projections
