import DiagramTransport.Compare

/-! The general parameterized comparison with HCFP. No fibrancy hypothesis
on the indexing simplicial set, nor representability of either diagram. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.Simplicial.DiagramTransport
open SpaceBridge Transfer Transfer.Reedy DirectedUniverse
open Transfer.Double Families Split
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500
open SpaceBridge.Transport

theorem homotopic_weak {S T : SSet.{u}} {f g : S ⟶ T} (e : Nonempty (SSet.Homotopy f g))
    (h : W g) : W f := by
  obtain ⟨H⟩ := e
  have t := map_eq_of_homotopy_of_inverts_anodyneExtensions toKanHomotopyCategory
    (fun _ _ _ hi ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions hi) H
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mpr
    (t.symm ▸ (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mp h)

/-- The actual prism map, with all higher parameters, identifies transformations
of diagrams of spaces with maps of the corresponding left fibrations. -/
theorem diagram_weak {B : SSet.{u+1}} (F G : B ⟶ spaces.{u}) :
    simplicialGeometricWeakEquivalences (diagramRightMappingToSections
      pointedSpacesProjection F G leftFibrations_pointedSpacesProjection) := by
  obtain ⟨a,ha⟩ := liftRow (X := Spaces) (F ≫ encodeSpaces)
  obtain ⟨b,hb⟩ := liftRow (X := Spaces) (G ≫ encodeSpaces)
  exact simplicialGeometricWeakEquivalences.of_postcomp _ (Real.out a b F G ha hb).hom
    (simplicialGeometricWeakEquivalences.of_isIso _)
    (homotopic_weak (Real.comparison a b F G ha hb)
      (simplicialGeometricWeakEquivalences.comp_mem _ _
        (Real.base_weak a b F G ha hb) (Real.motion_weak a b)))

end
end RSTT.Simplicial.DiagramTransport
