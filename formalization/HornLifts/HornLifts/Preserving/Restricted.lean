import HornLifts.Preserving.Point
import HornLifts.Preserving.Pullback

/-! Geometric lifts and their comparison with classifier fibers. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts.Diagrams
open Higher MarkedSSet
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1400
set_option maxHeartbeats 145000

variable {B X Y Z K : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {r : Z ⟶ B}

variable {L T : SSet.{u+1}}

/-- The comparison square acts by ordinary unstraightening on the
source and by the identity on unrestricted diagrams. -/
def comparisonSquare (B : SSet.{u}) (L : SSet.{u+1}) :
    Arrow.mk (coreToAll B L) ⟶ Arrow.mk (coreInclusion B.op L) :=
  Arrow.homMk (coreFunctor B L) (𝟙 _) ((coreToAll_eq B L).symm.trans
    (Category.comp_id _).symm)

abbrev pathComparison (B : SSet.{u}) (L : SSet.{u+1}) :=
  SimplicialMappingPath.map (comparisonSquare B L)

theorem compare_target :
    pathComparison B L ≫ SimplicialMappingPath.target (coreInclusion B.op L) =
      SimplicialMappingPath.target (coreToAll B L) :=
  (SimplicialMappingPath.map_target (comparisonSquare B L)).trans (Category.comp_id _)

theorem compare_path :
    pathComparison B L ≫ SimplicialMappingPath.path (coreInclusion B.op L) =
      SimplicialMappingPath.path (coreToAll B L) := by
  refine (SimplicialMappingPath.map_path (comparisonSquare B L)).trans ?_
  change _ ≫ (ihom _).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id,Category.comp_id]
  rfl

/-- The comparison retains the entire path in the ambient space. -/
def compareFibers (z : T ⟶ unrestrictedCore B.op L) :
    pullback (SimplicialMappingPath.target (coreToAll B L)) z ⟶
    pullback (SimplicialMappingPath.target (coreInclusion B.op L)) z :=
  pullback.lift (pullback.fst _ _ ≫ pathComparison B L) (choicesOver z)
    (by rw [Category.assoc,compare_target]; exact pullback.condition)

theorem compareFibers_weak (z : T ⟶ unrestrictedCore B.op L) :
    simplicialGeometricWeakEquivalences (compareFibers z) := by
  obtain ⟨p,hp,w⟩ := core_factor B L
  obtain ⟨q,hq,v⟩ := restriction_factor B.op L
  exact compare_pullback (coreInclusion B.op L) z p hp w q hq v _ (pullback.lift_snd ..)

theorem compareFibers_over (z : T ⟶ unrestrictedCore B.op L) :
    compareFibers z ≫ liftsOver z = choicesOver z := pullback.lift_snd ..

/-- Even at an arbitrary parameter, the same ambient path is used. -/
theorem compareFibers_path (z : T ⟶ unrestrictedCore B.op L) :
    compareFibers z ≫ pullback.fst _ z ≫
        SimplicialMappingPath.path (coreInclusion B.op L) =
      pullback.fst _ z ≫ SimplicialMappingPath.path (coreToAll B L) := by
  rw [← Category.assoc,compareFibers,pullback.lift_fst,Category.assoc,compare_path]

theorem compareFibers_source (z : T ⟶ unrestrictedCore B.op L) :
    compareFibers z ≫ pullback.fst _ z ≫
        SimplicialMappingPath.source (coreInclusion B.op L) =
      pullback.fst _ z ≫ SimplicialMappingPath.source (coreToAll B L) ≫ coreFunctor B L := by
  rw [← Category.assoc,compareFibers,pullback.lift_fst,Category.assoc]
  exact congrArg (pullback.fst _ z ≫ ·) (SimplicialMappingPath.map_source (comparisonSquare B L))

end RSTT.Grothendieck.HornLifts.Diagrams
