import NaturalYoneda.Corepresentable
import NaturalYoneda.Slices
import TwistedHCFP.Embedding

/-!
# Density of the classified Yoneda functor

Use the pointwise corepresentability result to handle the essential
image first. This step avoids both the HCFP density and the free
cocompletion conclusions. Essential images allow the Yoneda functor
to agree with the printed one only up to natural equivalence.
-/

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories HigherToposTheory
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial
namespace RSTT.Density
open TwistedTransfer RSTT.Simplicial.SpaceBridge
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500

section General

variable {B C : SSet.{u}} [B.Quasicategory] [C.Quasicategory]

private theorem essential_onto {j : B ⟶ C} (hj : SimplicialMap.IsFullyFaithful j) :
    SSet.categoricalEquivalences (toEssentialImage j) := by
  let D := essentialImageSubcategory j
  let i := toEssentialImage j
  let : D.toSSet.Quasicategory := fullSubcategory_quasicategory _
  apply (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse i).2
  constructor
  · obtain ⟨hi⟩ := (isFullyFaithful_fullSubcategory_ι (essentialImageProperty j)).ordinary
    constructor
    intro z
    cases z using SSet.HomotopyCategory.rec with
    | mk z =>
      obtain ⟨x,⟨e⟩⟩ := (mem_fullSubcategory_obj_zero (essentialImageProperty j) z.val).1 z.property
      cases x using SSet.HomotopyCategory.rec with
      | mk x =>
        exact ⟨SSet.HomotopyCategory.mk x, ⟨hi.preimageIso e⟩⟩
  · intro x y
    let k := LeanFormalizations.Quasicategories.rightMappingSpaceMap D.ι
      (i.app (op ⦋0⦌) x) (i.app (op ⦋0⦌) y)
    have h : IsIso k := isIso_rightMappingSpaceMap_fullSubcategory_ι (essentialImageProperty j) _ _
    let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
    let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
      (i.app (op ⦋0⦌) x) (i.app (op ⦋0⦌) y)
    let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
      (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)
    have hf := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
      j).1 hj x y
    rw [← SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan] at hf ⊢
    apply (SSet.categoricalEquivalences.cancel_right_of_respectsIso _ k).1
    rw [← rightMappingSpaceMap_comp]
    exact hf

omit [B.Quasicategory] [C.Quasicategory] in
private theorem eval_vertex (f : B ⟶ C) (x : B _⦋0⦌) :
    (evalAtVertex x C).app (op ⦋0⦌) (B.functionSpaceVertexEquiv C f) = f.app (op ⦋0⦌) x := by
  have h := uncurry_functionSpaceDiagramPoint f (Δ[0] : SSet.{u})
  simp only [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const] at h
  rw [← SSet.yonedaEquiv_const (B.functionSpaceVertexEquiv C f), ← SSet.yonedaEquiv_comp,
    comp_evalAtVertex, h, CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp,
    SSet.yonedaEquiv_const]

omit [B.Quasicategory] [C.Quasicategory] in
private theorem belongs {f g : B ⟶ C} (h : AreHomotopic f g) (x : B _⦋0⦌) :
    essentialImageProperty f (SSet.HomotopyCategory.mk (g.app (op ⦋0⦌) x)) := by
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h
  obtain ⟨e⟩ := h
  refine ⟨SSet.HomotopyCategory.mk x, ?_⟩
  have t := (SSet.mapHomotopyCategory (evalAtVertex x C)).mapIso e
  rw [SSet.mapHomotopyCategory_obj_mk, SSet.mapHomotopyCategory_obj_mk, eval_vertex,
    eval_vertex] at t
  exact ⟨t⟩

end General

variable {A : SSet.{u}} [A.Quasicategory]
  (j : (SSet.uliftFunctor.{u+1,u}).obj A ⟶ printedPresheaves A)
  (h : AreHomotopic j (printedYonedaEmbedding A))
  (Y : (printedPresheaves A) _⦋0⦌)

/-- The actual joined evaluation cone over the indexing slice. -/
abbrev cone {K : SSet.{u+1}} (i : K ⟶ printedPresheaves A)
    (y : (printedPresheaves A) _⦋0⦌) := linkEvaluation i (SSet.const (X := Δ[0]) y)

include h in
theorem evaluated (x : A _⦋0⦌) :
    IsColimitDiagram (cone (essentialImageSubcategory j).ι Y ≫
      evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}) := by
  let P := essentialImageProperty j
  let i := (essentialImageSubcategory j).ι
  let c := linkEvaluation i (SSet.const (X := Δ[0]) Y)
  let s := simplicialRightConeDiagram.app (relativeLink i (SSet.const (X := Δ[0]) Y))
  let r := evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}
  let p := simplicialUndercategoryProjection (SSet.const (X := Δ[0]) (printedYonedaVertex x))
  let T := Over.mk pointedSpacesProjection.{u}
  have hv : P (SSet.HomotopyCategory.mk (printedYonedaVertex x)) :=
    belongs h (ULift.up x)
  have hw := geometric P _ hv Y
  have hm : Rel ((Over.pullback c).obj (Over.mk p)) ((Over.pullback (c ≫ r)).obj T) :=
    ((Rel.of_zigzag (Corepresentation.corepresentable x)).change c).trans
      (Rel.iso ((Over.pullbackComp c r).app T).symm)
  obtain ⟨a,ha⟩ := hm
  have hp := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection (SSet.const (X := Δ[0]) (printedYonedaVertex x)))
  have h₁ : leftFibrations ((Over.pullback c).obj (Over.mk p)).hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp
  have h₂ : leftFibrations ((Over.pullback (c ≫ r)).obj T).hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  have e := (LeftFibrationCovariantZigzag.of_vertexFibres a h₁ h₂ ha).geometric_restriction_iff s
  rw [Over.mapPullbackAdj_counit_app, Over.mapPullbackAdj_counit_app] at e
  exact isColimitDiagram_of_geometric_pointedBaseInclusion _ (e.1 hw)

include h in
/-- The comma diagram for any equivalent presentation of Yoneda has
its canonical colimit, without a smallness assumption on the literal
index of simplices. -/
theorem of_equivalent (hj : SimplicialMap.IsFullyFaithful j) : IsColimitDiagram (cone j Y) := by
  let D := essentialImageSubcategory j
  let : D.toSSet.Quasicategory := fullSubcategory_quasicategory _
  let : ((SSet.uliftFunctor.{u+1,u}).obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  apply restrict_index (toEssentialImage j) D.ι (toEssentialImage_ι j) (essential_onto hj) Y
  let c := cone D.ι Y
  have hc (s : ((SSet.uliftFunctor.{u+1,u}).obj A.op) _⦋0⦌) :
      IsColimitDiagram (c ≫ evalAtVertex s spaces.{u}) := by
    obtain ⟨s, rfl⟩ := ULift.up_surjective s
    obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective s
    exact evaluated j h Y x
  exact (isColimitDiagram_functorSimplicialSet_iff c
    (fun s => ⟨_, (Category.assoc _ _ _).symm, hc s⟩)).2 hc

/-- HTT 5.1.5.3 for the actual functor curried from twisted arrows. -/
theorem classified : IsColimitDiagram (cone (TwistedTransfer.yoneda A) Y) :=
  of_equivalent _ (natural A) Y (TwistedTransfer.fullyFaithful A)

/-- The same argument for the literal printed cone. -/
theorem printed : IsColimitDiagram (printedYonedaDensityCone A Y) :=
  of_equivalent _ (.refl _) Y (Recovery.fullyFaithful A)

end
end RSTT.Density
