import NaturalYoneda.Density
import NaturalYoneda.BothVariables
import HigherToposTheory.Chapter5.PresheafUniversalProperty

/-!
# Free cocompletion for the classified functor

The forward Kan extension test uses the colimit just proved in Density.
For existence of extensions and the reverse test we use HCFP.
The comparison of restrictions uses only the cylinder argument for
precomposition and the classified-to-printed homotopy.
-/

open CategoryTheory Limits MonoidalClosed Opposite
open LeanFormalizations.Quasicategories HigherToposTheory
open HigherToposTheory.PresheafUniversalProperty
open scoped Simplicial
namespace RSTT.FreeCocompletion
open TwistedTransfer
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500

private theorem equivalent {B C : SSet.{u}} [B.Quasicategory] [C.Quasicategory]
    {f g : B ⟶ C} (e : AreHomotopic f g) (h : SSet.categoricalEquivalences g) :
    SSet.categoricalEquivalences f := by
  obtain ⟨k, hk, hk'⟩ := (SSet.categoricalEquivalences_iff_exists_inverse g).1 h
  refine (SSet.categoricalEquivalences_iff_exists_inverse f).2 ⟨k,?_,?_⟩
  · exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (AreHomotopic.comp_right k e)).trans hk
  · exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (AreHomotopic.comp_left k e)).trans hk'

variable (A : SSet.{u}) [A.Quasicategory] {C : SSet.{u+1}} [C.Quasicategory]

/-- Colimit-preserving functors are determined by the pointwise Kan
extension condition on the full subcategory of printed representables. -/
theorem kan {f : printedPresheaves A ⟶ C} (hf : PreservesSmallColimits f) :
    FullInclusionKanExtension.IsPointwiseLeftKan (printedYonedaRepresentativeVertices A) f := by
  intro X
  let := printedYonedaDensityIndex_degreewiseSmall A X
  have h := hf _ (Density.printed X)
  have hm := isCofinal_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences_printedYonedaDensityToRepresentables_any A X))
  change IsColimitDiagram (PointwiseKanExtension.linkEvaluation
    (printedYonedaRepresentables A).ι (SSet.yonedaEquiv.symm X) ≫ f)
  rw [SSet.yonedaEquiv_symm_zero]
  apply (isColimitDiagram_restrict_iff hm _).2
  change IsColimitDiagram (simplicialRightConeFunctor.map
    (printedYonedaDensityToRepresentables A X) ≫ printedYonedaRepresentableCone A X ≫ f)
  rwa [← Category.assoc, printedYonedaDensityToRepresentables_evaluation]

theorem printed (hC : AdmitsSmallColimits C) :
    SSet.categoricalEquivalences (yonedaRestriction A C) :=
  categoricalEquivalences_restriction_of_pointwiseLeftKan (printedYonedaEmbedding A)
    (Density.to_image _ (Recovery.fullyFaithful A)) PreservesSmallColimits
    (fun _ => ⟨preservesSmallColimits_of_isPointwiseLeftKan A, kan A⟩)
    (hasPointwiseExtensions_printedYonedaRepresentables A hC)

/-- Restriction along the classified embedding on the whole quasicategory
of small-colimit-preserving functors. -/
def restriction (C : SSet.{u+1}) :
    (colimitPreservingFunctors A C : SSet.{u+1}) ⟶
      (ihom ((SSet.uliftFunctor.{u+1,u}).obj A)).obj C :=
  (colimitPreservingFunctors A C).ι ≫ (pre (TwistedTransfer.yoneda A)).app C

theorem agreement (C : SSet.{u+1}) [C.Quasicategory] :
    AreHomotopic (restriction A C) (yonedaRestriction A C) :=
  AreHomotopic.comp_left (colimitPreservingFunctors A C).ι
    (NaturalYoneda.restrict (natural A) (𝟭 SSet) (fun e => e) C)

/-- HTT 5.1.5.6 for the actual embedding obtained from Tw(A). -/
theorem classified (hC : AdmitsSmallColimits C) :
    SSet.categoricalEquivalences (restriction A C) := by
  let : (colimitPreservingFunctors A C : SSet.{u+1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : ((ihom ((SSet.uliftFunctor.{u+1,u}).obj A)).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  exact equivalent (agreement A C) (printed A hC)

end
end RSTT.FreeCocompletion
