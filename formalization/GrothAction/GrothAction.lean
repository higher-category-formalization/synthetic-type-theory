import GrothAction.Value
import DiagramTransport

/-!
# From the ordinary action to the HCFP map on diagrams

The comparison has two legs through the interpretation of §8.
One leg supplies a weak equivalence from directed univalence. The other
identifies the HCFP comparison on the full simplicial parameter.
-/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial

namespace RSTT.Simplicial.GrothAction
open SpaceBridge SpaceBridge.Transport Transfer Transfer.Reedy DirectedUniverse
open Transfer.Double Families Split DiagramTransport
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

variable {B K : SSet.{u+1}} (a b : Hom (context B) Spaces.{u})
  (F G : B ⟶ spaces.{u}) (ha : row a = F ≫ encodeSpaces) (hb : row b = G ≫ encodeSpaces)

section
include ha hb

/-- A homotopy in the space of sections of the coded family. -/
theorem comparison : Nonempty (SSet.Homotopy
    (Real.action F G ≫ (Real.out a b F G ha hb).hom)
    (value a b (Real.base a b F G ha hb))) := by
  obtain ⟨t⟩ := existsReading a b (Real.base a b F G ha hb)
  exact same_action family_left ((Real.other_over a b F G ha hb).trans t.projection.symm)
    (((Real.other_zero a F G ha).trans (Real.run_zero a b _).symm).trans t.source.symm)
    (Real.other_one a b F G ha hb).symm t.atOne

theorem value_weak :
    W (value a b (Real.base a b F G ha hb)) :=
  homotopic_weak (motion a b _) (simplicialGeometricWeakEquivalences.comp_mem _ _
    (Real.base_weak a b F G ha hb) (Real.motion_weak a b))

end

/-- Place the interpreted action in HCFP's original section space. -/
def interpreted (ha : row a = F ≫ encodeSpaces) (hb : row b = G ≫ encodeSpaces) :
    diagramRightMappingSpace F G ⟶
      sectionSpace pointedSpacesProjection (diagramSourceProjection pointedSpacesProjection F ≫ G) :=
  value a b (Real.base a b F G ha hb) ≫ (Real.out a b F G ha hb).inv

section
include ha hb

/-- The uncurried value recovers the row of the open model's §8 term
after the specified isomorphism of the two presentations. -/
theorem interpreted_run :
    Sections.run (interpreted a b F G ha hb ≫ (Real.out a b F G ha hb).hom) =
      row (result a b (Real.base a b F G ha hb)).map := by
  rw [interpreted,Category.assoc,Iso.inv_hom_id,Category.comp_id,run]

theorem interpreted_weak : W (interpreted a b F G ha hb) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _ (value_weak a b F G ha hb)
    (simplicialGeometricWeakEquivalences.of_isIso (Real.out a b F G ha hb).inv)

/-- The comparison in the literal target, prior to taking homotopy classes. -/
theorem original : Nonempty (SSet.Homotopy
    (diagramRightMappingToSections pointedSpacesProjection F G leftFibrations_pointedSpacesProjection)
    (interpreted a b F G ha hb)) := by
  let e := Real.out a b F G ha hb
  obtain ⟨h⟩ := comparison a b F G ha hb
  have w : Nonempty (SSet.Homotopy ((Real.action F G ≫ e.hom) ≫ e.inv)
      (interpreted a b F G ha hb)) :=
    ⟨SSet.RelativeMorphism.Homotopy.postcomp h (SSet.RelativeMorphism.botEquiv.symm e.inv)
      (SSet.Subcomplex.isInitialBot.hom_ext _ _)⟩
  rw [Category.assoc,Iso.hom_inv_id,Category.comp_id] at w
  exact w

end

/-- No assumption on B or on representability. The intermediate weak
equivalence is the application of the derived RSTT action. -/
theorem diagram_weak {B : SSet.{u+1}} (F G : B ⟶ spaces.{u}) :
    simplicialGeometricWeakEquivalences (diagramRightMappingToSections
      pointedSpacesProjection F G leftFibrations_pointedSpacesProjection) := by
  obtain ⟨a,ha⟩ := liftRow (X := Spaces) (F ≫ encodeSpaces)
  obtain ⟨b,hb⟩ := liftRow (X := Spaces) (G ≫ encodeSpaces)
  exact homotopic_weak (original a b F G ha hb) (interpreted_weak a b F G ha hb)

end
end RSTT.Simplicial.GrothAction
