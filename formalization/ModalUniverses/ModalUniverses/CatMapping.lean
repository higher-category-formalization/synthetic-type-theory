import ModalUniverses.CatModel
import HigherToposTheory.Chapter4.GeometricUniverseLift

/-! Flat functions between decoded categories and mapping spaces.
The two changes of size and the map from the evaluated flat counit
are retained in the comparison. -/
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.Categories
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
open RSTT.RezkComparison RSTT.Simplicial.Split.Classified
open RSTT.Simplicial.Split.External.Native
open Lock Rules OpenCodes.Geometry
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5400
open RSTT.FlatComparison

abbrev vertexOf (X : Val category.{u}) := global catInfinity X
abbrev functor (a b : Val category.{u}) := (ihom (named a).1).obj (named b).1

local instance (X : SmallQuasicategory.{u}) : X.1.Quasicategory := X.2
local instance (a b : Val category.{u}) : (functor a b).Quasicategory :=
  quasicategory_ihom _ _

variable (a b : Val category.{u})

abbrev hom := HigherToposTheory.rightMappingSpace (vertexOf a) (vertexOf b)
abbrev enriched := named a ⟶[SSet.{u+1}] named b
abbrev functions := rowZero.obj (Reedy.obj
  (resolution (nerve (functor a b)) (terminalFib (functor a b))).total)

def toEnriched : (SSet.uliftFunctor.{u+1,u}).obj (functions a b) ⟶ enriched a b :=
  (SSet.uliftFunctor.{u+1,u}).map (flatToCore (functor a b)) ≫
    (catInfinity.homIsoULiftEquivalenceCore (named a) (named b)).inv

theorem enriched_weak : simplicialGeometricWeakEquivalences (toEnriched a b) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _
    ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).mpr (flatToCore_weak _))
    (simplicialGeometricWeakEquivalences.of_isIso _)

abbrev mate := projectionMate coherentRightMappingAdjunction.{u+1} coherentRightMappingProjection

def toHom : enriched a b ⟶ hom a b :=
  mate.app (enriched a b) ≫ (coherentNerveRightMappingIso (vertexOf a) (vertexOf b)).inv

theorem hom_weak : simplicialGeometricWeakEquivalences (toHom a b) := by
  have : (enriched a b).KanComplex := catInfinity.kanComplex_hom _ _
  have := isIso_map_projectionMate coherentRightMappingAdjunction coherentRightMappingProjection
    isIso_map_coherentRightMappingProjection (enriched a b)
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map
      (mate.app (enriched a b)) inferInstance) (simplicialGeometricWeakEquivalences.of_isIso _)

def directed : (SSet.uliftFunctor.{u+1,u}).obj (functions a b) ⟶ hom a b :=
  toEnriched a b ≫ toHom a b

theorem directed_weak : simplicialGeometricWeakEquivalences (directed a b) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _ (enriched_weak a b) (hom_weak a b)

theorem inclusion :
    toEnriched a b ≫ catInfinity.homInclusion (named a) (named b) =
      (SSet.uliftFunctor.{u+1,u}).map (flatToCore (functor a b)) ≫
        (SSet.uliftFunctor.{u+1,u}).map (SSet.equivalenceCore (functor a b)).ι ≫
        simplicialULiftExpComparison.{u,u+1} (named a).1 (named b).1 := by
  rw [toEnriched,Category.assoc,← catInfinity.homIsoULiftEquivalenceCore_hom_comp,
    Iso.inv_hom_id_assoc]

end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.Categories
