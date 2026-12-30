module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.TwistedYonedaClassification
public import HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter4.WeakExponentialLimit.TwistedYonedaClassification
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEquivalence
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEndpoint
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter3.PointedSpacesComparisonIso
import all HigherToposTheory.Chapter5.CoherentCovariantYoneda
import all HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import all HigherToposTheory.Chapter1.DiscreteSpaces
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all LeanFormalizations.Quasicategories.EnrichedOverNerve
import all Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import all Mathlib.CategoryTheory.ComposableArrows.Basic
import all Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import all Mathlib.CategoryTheory.Monoidal.Closed.Basic
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.WalkingLabel
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedNerveMapping
import all HigherToposTheory.Chapter1.EnrichedOrdinalTail
/-! The canonical cone, with its tip computed at the identity. -/

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory Limits
open MonoidalCategory MonoidalClosed Opposite SSet LeanFormalizations.Quasicategories
open HigherToposTheory WeakExponentialLimit TwistedYoneda WalkingFiber
open scoped Simplicial
namespace RSTT.NormalizedYoneda.Cone
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
set_option maxRecDepth 5200

variable {A : SSet.{u}} (x : A _⦋0⦌)

private abbrev J₀ := constantLabel (ordinal.{u} 1) (realizationSingularCategory A)
  (printedYonedaObject x)
private abbrev J₁ :=
  ordinaryChainSimplex (ComposableArrows.mk₁
    (selectedPointArrow (originalIdentityValue x) (printedYonedaIdentity x)).op)

private theorem computes :
    kanConeSimplex (n:=0) (rsKan A) (J₀ x) = J₁ x := by
  refine ordinalCone_ext ?_ ?_ ?_
  · rw [kanConeSimplex_face]
    apply (simplicialNerveVertexEquiv (KanCat.{u}ᵒᵖ)).injective
    rfl
  · rw [kanConeSimplex_tip]
    rfl
  · intro i
    have e : i = ⟨⟨0⟩⟩ := by
      cases i with | mk t =>
        cases t with | up v =>
          rw [Fin.eq_zero v]
    subst i
    erw [kanConeSimplex_mixed]
    unfold J₁
    erw [ordinaryChainSimplex_map _ _ _ (by decide)]
    change _ ≫ _ = _ ≫ (eHomEquiv SSet (selectedPointArrow (originalIdentityValue x)
      (printedYonedaIdentity x)))
    unfold selectedPointArrow
    rw [Equiv.apply_symm_apply]
    unfold TwistedYoneda.mixedMap J₀ constantLabel
    change (_ ≫ toUnit _ ≫ eHomEquiv SSet (𝟙 _)) ≫ _ = _
    rw [Category.assoc,Category.assoc, comp_toUnit_assoc]
    apply congrArg (fun f => toUnit _ ≫ f)
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    rfl

private abbrev chart := RelativeNerve.pointedSpacesSliceOppositeIso.{u} ≪≫
  simplicialOvercategoryIsoShared RelativeNerve.rightSpacesPoint.{u}

private def raw (A : SSet.{u}) :
    (SSet.uliftFunctor.{u+1,u}).obj (twistedArrow A) ⟶
      (simplicialUndercategory onePointSpaceVertex.{u}).op :=
  TwistedYoneda.originalToPointExtensions A ≫ chart.inv

private theorem raw_over (A : SSet.{u}) : raw A ≫ opFunctor.map pointedSpacesProjection =
    SSet.uliftFunctor.map (twistedArrowProjection A) ≫ rightYonedaLabel A := by
  have he : chart.hom ≫ leftJoinExtensionsProjection RelativeNerve.rightSpacesPoint.{u} =
      opFunctor.map pointedSpacesProjection ≫ (simplicialNerveOppositeIso KanCat.{u}).hom := by
    rw [chart,Iso.trans_hom,Category.assoc,simplicialOvercategoryIsoShared_projection,
      RelativeNerve.pointedSpacesSliceOppositeIso_projection]
  apply (cancel_mono (simplicialNerveOppositeIso KanCat.{u}).hom).1
  rw [Category.assoc, ← he,raw,Category.assoc,Iso.inv_hom_id_assoc,
    TwistedYoneda.originalToPointExtensions_projection,Category.assoc]

private theorem top_id : (HigherToposTheory.topUnit A).app (op ⦋1⦌) (Edge.id x).edge =
    J₀ x := by
  have e : (Edge.id x).edge = (SSet.const x : Δ[0] ⟶ A).app (op ⦋1⦌)
      (stdSimplex.objEquiv.symm (SimplexCategory.σ (0 : Fin 1))) := by
    rw [SSet.const_app]
    change A.map (SimplexCategory.σ (0 : Fin 1)).op x = A.map _ x
    rw [show (unop (op ⦋1⦌)).const ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]
  rw [e,topUnit_const]

private theorem raw_identity :
    SSet.const (Y := (SSet.uliftFunctor.{u+1,u}).obj (twistedArrow A))
      (ULift.up (Edge.id x).edge) ≫ raw A = reversePoint (literalClassifiedPoint x) := by
  apply (cancel_mono chart.hom).1
  rw [Category.assoc,raw,Category.assoc, Iso.inv_hom_id,Category.comp_id]
  apply SSet.yonedaEquiv.injective
  apply Under.UnderMorphism.ext
  rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv_const]
  change (pointExtensionSimplex (n:=0) (rsKan A)
      ((HigherToposTheory.topUnit A).app (op ⦋1⦌) (Edge.id x).edge)).right = _
  rw [top_id]
  apply (cancel_epi joinPointIso.inv).1
  have h := pointedSpacesSliceOpposite_edge (literalClassifiedPoint x)
  rw [overPointEdge,overPoint_join,Category.assoc] at h
  refine Eq.trans ?_ h.symm
  rw [literalClassifiedPoint_computed,pointedSpacePointFromOpposite_edge,originalRightSpacePoint_edge,
    ordinaryIntervalEdge_op]
  change joinPointIso.inv ≫ (HigherToposTheory.simplicialJoinStdIso 0 0).hom ≫
      kanConeMap (rsKan A) (J₀ x) = _
  rw [RelativeNerve.iso_to_stdSimplex_eq (HigherToposTheory.simplicialJoinStdIso 0 0) joinPointIso,
    Iso.inv_hom_id_assoc,kanConeMap,computes]

/-- The point-extension cone of the pinned HCFP classification. The
identity statement refers to the literal undercategory-to-classifier map. -/
public theorem universalCone (A : SSet.{u}) :
    ∃ d : (SSet.uliftFunctor.{u+1,u}).obj (twistedArrow A) ⟶
        (simplicialUndercategory onePointSpaceVertex.{u}).op,
      d ≫ opFunctor.map pointedSpacesProjection =
        SSet.uliftFunctor.map (twistedArrowProjection A) ≫ rightYonedaLabel A ∧
      ∀ x : A _⦋0⦌,
        SSet.const (Y := (SSet.uliftFunctor.{u+1,u}).obj (twistedArrow A))
          (ULift.up (Edge.id x).edge) ≫ d = (SSet.stdSimplex.opIso ⦋0⦌).inv ≫
            opFunctor.map (printedYonedaStrictIdentity x ≫ printedYonedaStrictToPullback x ≫
              pullback.fst pointedSpacesProjection (printedYonedaPresheaf x)) :=
  ⟨raw A, raw_over A, raw_identity⟩


end
end RSTT.NormalizedYoneda.Cone
