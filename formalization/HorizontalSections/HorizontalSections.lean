import HorizontalSections.Universal
import DiagramTransport.Output

/-! Change the target family by a pullback and evaluate at the literal
identity in HCFP's strict slice. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.HorizontalSections
open YonedaBridge
open ReedySliceRestriction
open CartesianMonoidalCategory MonoidalClosed
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500
open Simplicial.SpaceBridge Simplicial.DiagramTransport
variable {D T E B C : SSet.{u}} {p : E ⟶ C}

def along (p : E ⟶ C) (f : B ⟶ C) (g : D ⟶ B) :=
  Output.change (IsPullback.of_hasPullback p f) (Iso.refl _) g (g ≫ f) rfl

theorem along_iso (p : E ⟶ C) (f : B ⟶ C) (g : D ⟶ B) : IsIso (along p f g) :=
  Output.iso (IsPullback.of_hasPullback p f) (Iso.refl _) _ _ rfl

theorem along_run (p : E ⟶ C) (f : B ⟶ C) (g : D ⟶ B) {K : SSet.{u}}
    (s : K ⟶ sectionSpace (pullback.snd p f) g) :
    Sections.run (s ≫ along p f g) = Sections.run s ≫ pullback.fst p f := by
  rw [along,Output.run_change,Iso.refl_hom,id_whiskerRight,Category.id_comp]

theorem base_change (f : B ⟶ C) (g : D ⟶ B) (i : T ⟶ D)
    (h : W (sectionSpaceRestriction i (pullback.snd p f) g)) :
    W (sectionSpaceRestriction i p (g ≫ f)) := by
  have r {A T : SSet.{u}} (s : A ⟶ sectionSpace p (g ≫ f)) (k : T ⟶ D) :
      Sections.run (s ≫ sectionSpaceRestriction k p (g ≫ f)) = k ▷ A ≫ Sections.run s :=
    restriction_run _ _ _ _
  have d : along p f g ≫ sectionSpaceRestriction i p (g ≫ f) =
      sectionSpaceRestriction i (pullback.snd p f) g ≫ along p f (i ≫ g) := by
    apply Sections.ext
    rw [r,along_run]
    have t := along_run p f g (𝟙 _)
    have v := restriction_run (pullback.snd p f) g i (𝟙 _)
    rw [Category.id_comp] at t v
    rw [t]
    unfold Sections.run
    rw [v,Category.assoc]
  have := along_iso p f g
  have := along_iso p f (i ≫ g)
  apply simplicialGeometricWeakEquivalences.of_precomp (along p f g) _
    (simplicialGeometricWeakEquivalences.of_isIso _)
  rw [d]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ h
    (simplicialGeometricWeakEquivalences.of_isIso _)

/-- Realize the unit calculation of §9 in the actual pullback of any family. -/
theorem over [B.Quasicategory] (hp : leftFibrations p) (f : B ⟶ C) (x : B _⦋0⦌) :
    W (sectionSpaceRestriction (pin (pointUndercategoryIdentity x)) p
      (joinExtensionsProjection (pin x) ≫ f)) :=
  base_change f _ _ (join (leftFibrations.of_isPullback (IsPullback.of_hasPullback p f) hp) x)

/-- HCFP evaluates at the identity in a strict slice, with both universe
lifts and the opposite in the original formulation. -/
theorem identity {A : SSet.{u}} [A.Quasicategory] (x y : A _⦋0⦌) :
    simplicialGeometricWeakEquivalences (printedYonedaSectionIdentityEvaluation x y) := by
  let B := SSet.uliftFunctor.{u+1,u}.obj A.op
  let : A.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : B.Quasicategory := (quasicategory_ulift_iff A.op).2 inferInstance
  let z : B _⦋0⦌ := printedYonedaEvaluationVertex x
  let e := simplicialUndercategoryIsoShared (pin z)
  have q : e.inv ≫ printedYonedaStrictProjection x = joinExtensionsProjection (pin z) := by
    rw [printedYonedaStrictProjection,← simplicialUndercategoryIsoShared_projection]
    exact e.inv_hom_id_assoc _
  rw [printedYonedaSectionIdentityEvaluation,pointSectionEvaluation]
  refine simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.comp_mem _ _ ?_
      (simplicialGeometricWeakEquivalences.of_isIso _))
    (simplicialGeometricWeakEquivalences.of_isIso _)
  change W (sectionSpaceRestriction (pin (pointUndercategoryIdentity z) ≫ e.inv) _ _)
  rw [← earlier,← Category.assoc,q]
  exact over leftFibrations_pointedSpacesProjection (printedYonedaPresheaf y) z

end
end RSTT.HorizontalSections
