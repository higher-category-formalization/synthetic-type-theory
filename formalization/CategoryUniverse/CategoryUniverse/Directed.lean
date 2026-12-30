import CategoryUniverse.Exponential

/-! The comparison now starts at the actual flat of the internal
exponential of the two decoded categories. -/
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.CategoryUniverse
open Simplicial.Transfer Simplicial.Transfer.Double Simplicial.Transfer.Reedy
open Simplicial.Split Simplicial.Families Simplicial.DirectedUniverse.Modal.Resolved
open World World.Categories Simplicial.DirectedUniverse.Modal.OpenCodes.Geometry
open RSTT.RezkComparison RSTT.Simplicial.Split.Classified
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option maxRecDepth 5100

local instance (X : SmallQuasicategory.{u}) : X.1.Quasicategory := X.2
variable (a b : Val category.{u})

abbrev flatFunctions := actualFunctions (named a).1 (named b).1

def classifiedMap : (SSet.uliftFunctor.{u+1,u}).obj (flatFunctions a b) ⟶ enriched a b :=
  (SSet.uliftFunctor.{u+1,u}).map (toCore (named a).1 (named b).1) ≫
    (catInfinity.homIsoULiftEquivalenceCore (named a) (named b)).inv

def glue : (SSet.uliftFunctor.{u+1,u}).obj (flatFunctions a b) ⟶ Categories.hom a b :=
  classifiedMap a b ≫ toHom a b

theorem directed_univalence : simplicialGeometricWeakEquivalences (glue a b) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.comp_mem _ _
      ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).mpr
        (toCore_weak (named a).1 (named b).1))
      (simplicialGeometricWeakEquivalences.of_isIso _)) (hom_weak a b)

theorem inclusion :
    classifiedMap a b ≫ catInfinity.homInclusion (named a) (named b) =
      (SSet.uliftFunctor.{u+1,u}).map (toCore (named a).1 (named b).1) ≫
        (SSet.uliftFunctor.{u+1,u}).map (SSet.equivalenceCore (functor a b)).ι ≫
        simplicialULiftExpComparison.{u,u+1} (named a).1 (named b).1 := by
  rw [classifiedMap,Category.assoc,← catInfinity.homIsoULiftEquivalenceCore_hom_comp,
    Iso.inv_hom_id_assoc]

/-- Both sides are Kan. This upgrades the comparison to an actual
simplicial homotopy inverse. -/
theorem inverse : HasSimplicialHomotopyInverse (glue a b) := by
  have : (flatFunctions a b).KanComplex :=
    GroupoidAxes.horizontalKan (RSTT.FlatComparison.ResolvedCore.space (resolution (exp (named a).1 (named b).1)
      (display (named a).1 (named b).1)))
  have : ((SSet.uliftFunctor.{u+1,u}).obj (flatFunctions a b)).KanComplex := by infer_instance
  have : (Categories.hom a b).KanComplex := HigherToposTheory.rightMappingSpace_kanComplex _ _
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).mp
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mp
      (directed_univalence a b))

end
end RSTT.CategoryUniverse
