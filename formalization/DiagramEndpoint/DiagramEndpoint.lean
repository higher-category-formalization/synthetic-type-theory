import DiagramEndpoint.Calculation
import CoherentYoneda.Representing

/-!
# Restriction to a strict representable

The source comparison is a universal fiberwise equivalence. This
suffices for restriction of sections, independently of what happens
when the sections are evaluated at the identity.
-/

open CategoryTheory Limits Opposite
open LeanFormalizations.Quasicategories HigherToposTheory
open scoped Simplicial

namespace RSTT.DiagramEndpoint
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 5200

open RSTT.YonedaBridge RSTT.Simplicial.SpaceBridge

variable {A : SSet.{u}} [A.Quasicategory] (x y : A _⦋0⦌)

/-- Change the source of a family from the classified pullback to the
literal point undercategory. -/
theorem restrict :
    simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction (printedYonedaStrictToPullback x) pointedSpacesProjection
        (diagramSourceProjection pointedSpacesProjection (printedYonedaPresheaf x) ≫
          printedYonedaPresheaf y)) := by
  have hc := cofinal (Fixed.compare x) (Fixed.left x) (spec_left _) (fun v => Fixed.universal x v)
  exact simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hc.hasSimplicialHomotopyInverse_restriction leftFibrations_pointedSpacesProjection
      (diagramSourceProjection pointedSpacesProjection (printedYonedaPresheaf x) ≫
        printedYonedaPresheaf y))

/-- It suffices to establish the general transport comparison on the
two given diagrams. Both changes of presentation are isomorphisms. -/
theorem sections
    (h : simplicialGeometricWeakEquivalences
      (diagramRightMappingToSections pointedSpacesProjection
        (printedYonedaPresheaf x) (printedYonedaPresheaf y)
        leftFibrations_pointedSpacesProjection)) :
    simplicialGeometricWeakEquivalences (printedYonedaRightMappingToSections x y) := by
  unfold printedYonedaRightMappingToSections
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
    (simplicialGeometricWeakEquivalences.comp_mem _ _ h
      (simplicialGeometricWeakEquivalences.comp_mem _ _ (restrict x y)
        (MorphismProperty.of_isIso _ _)))

/-- Specialize a uniform theorem about diagrams of spaces. -/
theorem sections_of_all
    (h : ∀ {B : SSet.{u+1}} (F G : B ⟶ spaces.{u}),
      simplicialGeometricWeakEquivalences (diagramRightMappingToSections
        pointedSpacesProjection F G leftFibrations_pointedSpacesProjection)) :
    simplicialGeometricWeakEquivalences (printedYonedaRightMappingToSections x y) :=
  sections x y (h _ _)

end
end RSTT.DiagramEndpoint
