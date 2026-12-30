import HorizontalSections
import GrothAction
import DiagramEndpoint

/-!
# Evaluation of the printed Yoneda functor against arbitrary presheaves

Apply the interpreted §8 action to two diagrams of spaces. Change its
source to the strict representable, then use the transferred §9 theorem
to evaluate at its literal identity. The target can be any presheaf.
-/

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories HigherToposTheory
open scoped Simplicial

namespace RSTT.BiEvaluation
open YonedaBridge Simplicial.SpaceBridge
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 5200

variable {A : SSet.{u}} (x : A _⦋0⦌) (F : (SSet.uliftFunctor.{u+1,u}).obj A.op ⟶ spaces.{u})

/-- Right mapping space out of the actual vertex of the printed embedding. -/
abbrev transformations :=
  HigherToposTheory.rightMappingSpace (printedYonedaVertex x) (SSet.functionSpaceVertexEquiv _ _ F)

/-- The strict fiber of the pointed projection over the original value. -/
abbrev value :=
  pullback pointedSpacesProjection
    (SSet.const (X := Δ[0]) (F.app (op ⦋0⦌) (printedYonedaEvaluationVertex x)))

def asDiagram : transformations x F ⟶ diagramRightMappingSpace (printedYonedaPresheaf x) F :=
  eqToHom (by rw [transformations, printedYonedaPresheaf_asVertex x])

theorem projection :
    printedYonedaStrictToPullback x ≫
      diagramSourceProjection pointedSpacesProjection (printedYonedaPresheaf x) ≫ F =
      printedYonedaStrictProjection x ≫ F := by
  rw [diagramSourceProjection, ← Category.assoc, printedYonedaStrictToPullback_projection]

/-- Transport along a family of transformations and restrict along
the single map from the strict slice into the classified pullback. -/
def toSections : transformations x F ⟶
    sectionSpace pointedSpacesProjection (printedYonedaStrictProjection x ≫ F) :=
  asDiagram x F ≫
    diagramRightMappingToSections pointedSpacesProjection
      (printedYonedaPresheaf x) F leftFibrations_pointedSpacesProjection ≫
    sectionSpaceRestriction (printedYonedaStrictToPullback x) pointedSpacesProjection
      (diagramSourceProjection pointedSpacesProjection (printedYonedaPresheaf x) ≫ F) ≫
    eqToHom (congrArg (sectionSpace pointedSpacesProjection) (projection x F))

theorem target :
    printedYonedaStrictIdentity x ≫ printedYonedaStrictProjection x ≫ F =
      SSet.const (F.app (op ⦋0⦌) (printedYonedaEvaluationVertex x)) := by
  rw [← Category.assoc, printedYonedaStrictIdentity_projection, SSet.const_comp]

/-- Keep the target of the point restriction in HCFP's pointed-fiber convention. -/
def atIdentity : sectionSpace pointedSpacesProjection (printedYonedaStrictProjection x ≫ F) ⟶
    value x F :=
  pointSectionEvaluation pointedSpacesProjection
    (printedYonedaStrictProjection x ≫ F) (printedYonedaStrictIdentity x) ≫
  eqToHom (congrArg (fun a : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u} =>
    pullback pointedSpacesProjection a) (target x F))

def evaluate : transformations x F ⟶ value x F :=
  toSections x F ≫ atIdentity x F

theorem factor : evaluate x F = toSections x F ≫ atIdentity x F := rfl

section Representable
variable (y : A _⦋0⦌)

/-- Only the target vertex changes presentation when specializing to
the presheaf represented by y. The source is already the printed vertex. -/
def representableCast :
    HigherToposTheory.rightMappingSpace (printedYonedaVertex x) (printedYonedaVertex y) ⟶
      transformations x (printedYonedaPresheaf y) :=
  eqToHom (by rw [transformations, printedYonedaPresheaf_asVertex y])

theorem representable_sections :
    representableCast x y ≫ toSections x (printedYonedaPresheaf y) =
      printedYonedaRightMappingToSections x y := by
  unfold representableCast toSections asDiagram printedYonedaRightMappingToSections
  rw [eqToHom_trans_assoc]

theorem representable_identity :
    atIdentity x (printedYonedaPresheaf y) = printedYonedaSectionIdentityEvaluation x y := rfl

/-- This comparison is an equality of simplicial maps before localization. -/
theorem representable_evaluate :
    representableCast x y ≫ evaluate x (printedYonedaPresheaf y) =
      printedYonedaRightMappingToSections x y ≫ printedYonedaSectionIdentityEvaluation x y := by
  rw [factor, ← Category.assoc, representable_sections, representable_identity]

end Representable

section Comparison
variable [A.Quasicategory]

/-- Cofinality of the source change works uniformly in the target diagram. -/
theorem restrict : W
    (sectionSpaceRestriction (printedYonedaStrictToPullback x) pointedSpacesProjection
      (diagramSourceProjection pointedSpacesProjection (printedYonedaPresheaf x) ≫ F)) := by
  have hc := DiagramEndpoint.cofinal (Fixed.compare x) (Fixed.left x) (spec_left _)
    (fun v => Fixed.universal x v)
  exact simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hc.hasSimplicialHomotopyInverse_restriction leftFibrations_pointedSpacesProjection
      (diagramSourceProjection pointedSpacesProjection (printedYonedaPresheaf x) ≫ F))

theorem sections_weak : W (toSections x F) := by
  unfold toSections asDiagram
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
    (simplicialGeometricWeakEquivalences.comp_mem _ _
      (Simplicial.GrothAction.diagram_weak _ _)
      (simplicialGeometricWeakEquivalences.comp_mem _ _ (restrict x F)
        (MorphismProperty.of_isIso _ _)))

open RSTT.HorizontalSections in
theorem identity_weak : W (atIdentity x F) := by
  let B := SSet.uliftFunctor.{u+1,u}.obj A.op
  let : A.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : B.Quasicategory := (quasicategory_ulift_iff A.op).2 inferInstance
  let z : B _⦋0⦌ := printedYonedaEvaluationVertex x
  let e := simplicialUndercategoryIsoShared (pin z)
  have q : e.inv ≫ printedYonedaStrictProjection x = joinExtensionsProjection (pin z) := by
    rw [printedYonedaStrictProjection, ← simplicialUndercategoryIsoShared_projection]
    exact e.inv_hom_id_assoc _
  rw [atIdentity, pointSectionEvaluation]
  refine simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.comp_mem _ _ ?_
      (simplicialGeometricWeakEquivalences.of_isIso _))
    (simplicialGeometricWeakEquivalences.of_isIso _)
  change W (sectionSpaceRestriction (pin (pointUndercategoryIdentity z) ≫ e.inv) _ _)
  rw [← earlier, ← Category.assoc, q]
  exact over leftFibrations_pointedSpacesProjection F z

/-- Yoneda for every presheaf, via the actual action and the actual
point restriction. No representability hypothesis on F is needed. -/
theorem weak : simplicialGeometricWeakEquivalences (evaluate x F) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _ (sections_weak x F) (identity_weak x F)

/-- The representable case recovered from the unrestricted theorem. -/
theorem representable_weak (y : A _⦋0⦌) :
    W (printedYonedaRightMappingToSections x y ≫ printedYonedaSectionIdentityEvaluation x y) := by
  rw [← representable_evaluate]
  unfold representableCast
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _) (weak x (printedYonedaPresheaf y))

end Comparison

end
end RSTT.BiEvaluation
