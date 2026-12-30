import ReedyModel.Restriction
import LeanFormalizations.CompleteSegalSpaces.YonedaArrowComparison

/-!
# Vertical parameters

Use the actual HCFP family correspondence for all simplicial parameters.
This file records its functoriality in that parameter and the evaluation
of a family at a specified point.
-/
open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.Split.VerticalSlice
open Transfer Transfer.Double Transfer.Reedy Families
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000


variable {K L : SSet.{u}} {A E X : BisimplicialSet.{u}}

abbrev verticalMap (i : L ⟶ K) := ReedySliceRestriction.parameterMap i

theorem in_param (i : L ⟶ K) (f : verticalParameter K ⟶ X) :
    verticalParameterHomEquiv L X (verticalMap i ≫ f) =
      i ≫ verticalParameterHomEquiv K X f :=
  verticallyDiscreteAdjRowZero.homEquiv_naturality_left i (horizontalColumnFunctors.flip.map f)

theorem in_base (f : verticalParameter K ⟶ E) (g : E ⟶ X) :
    verticalParameterHomEquiv K X (f ≫ g) =
      verticalParameterHomEquiv K E f ≫ g.app (op ⦋0⦌) :=
  verticallyDiscreteAdjRowZero.homEquiv_naturality_right
    (horizontalColumnFunctors.flip.map f) (horizontalColumnFunctors.flip.map g)

theorem in_param_inv (i : L ⟶ K) (f : K ⟶ X.obj (op ⦋0⦌)) :
    (verticalParameterHomEquiv L X).symm (i ≫ f) =
      verticalMap i ≫ (verticalParameterHomEquiv K X).symm f := by
  apply (verticalParameterHomEquiv L X).injective
  rw [Equiv.apply_symm_apply,in_param,Equiv.apply_symm_apply]

theorem slice_natural (p : E ⟶ X) (f : A ⟶ X) (i : L ⟶ K)
    (s : K ⟶ verticalSliceMappingSpace p f) :
    (verticalSliceMappingSpaceHomEquiv p f L (i ≫ s)).val =
      A ◁ verticalMap i ≫ (verticalSliceMappingSpaceHomEquiv p f K s).val :=
  ReedySliceRestriction.family_precomp p f i s

def constantPair (i : vertexObject ⟶ A) (K : SSet.{u}) :
    verticalParameter K ⟶ A ⊗ verticalParameter K :=
  CartesianMonoidalCategory.lift (vertexObjectIsTerminal.from _ ≫ i) (𝟙 _)

theorem family_at (i : vertexObject ⟶ A) (t : K ⟶ verticalMappingObject A E) :
    verticalParameterHomEquiv K E (constantPair i K ≫ verticalMappingFamilyEquiv A E K t) =
      t ≫ (evaluationAtPoint i E).app (op ⦋0⦌) := by
  let b := (verticalParameterHomEquiv K ((ihom A).obj E)).symm t
  have k : constantPair i K ≫ MonoidalClosed.uncurry b = b ≫ evaluationAtPoint i E := by
    rw [constantPair,MonoidalClosed.uncurry_eq,evaluationAtPoint,← Category.assoc,
      ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc,CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.whiskerLeft_fst]
      rw [← Category.assoc]
      exact congrArg (· ≫ i) (vertexObjectIsTerminal.hom_ext _ _)
    · simp
  change verticalParameterHomEquiv K E (constantPair i K ≫ MonoidalClosed.uncurry b) = _
  rw [k,in_base,show verticalParameterHomEquiv K _ b = t from Equiv.apply_symm_apply _ _]

theorem slice_at (p : E ⟶ X) (f : A ⟶ X) (i : vertexObject ⟶ A)
    (s : K ⟶ verticalSliceMappingSpace p f) :
    s ≫ verticalSlicePointEvaluation p f i ≫ pullback.fst _ _ =
      verticalParameterHomEquiv K E
        (constantPair i K ≫ (verticalSliceMappingSpaceHomEquiv p f K s).val) := by
  rw [verticalSlicePointEvaluation,pullback.lift_fst,← Category.assoc]
  exact (family_at i (s ≫ pullback.fst _ _)).symm

/-- A representability argument internal to the chosen simplicial universe. -/
def representing {S T : SSet.{u}}
    (k : ∀ K : SSet.{u}, (K ⟶ S) ≃ (K ⟶ T))
    (h : ∀ {K L : SSet.{u}} (i : L ⟶ K) (s : K ⟶ S), k L (i ≫ s) = i ≫ k K s) :
    S ≅ T where
  hom := k S (𝟙 _)
  inv := (k T).symm (𝟙 _)
  hom_inv_id := by
    apply (k S).injective
    rw [h,Equiv.apply_symm_apply,Category.comp_id]
  inv_hom_id := by rw [← h,Category.comp_id,Equiv.apply_symm_apply]

end
end RSTT.Simplicial.Split.VerticalSlice
