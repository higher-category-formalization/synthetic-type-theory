import SimplicialModels.Fillers
import Weighted

/-!
# From the typed restriction map to weighted tests on arbitrary horns

This interface connects the two experiments at an equality of maps
and a common lifting predicate. It has no model category prerequisites.
-/
namespace RSTT.Simplicial.Families
open Transfer Transfer.Double Transfer.Weighted

universe u
variable (X : Double.{u})

/-- A.21 with the interpreted Foundation term on the right. -/
theorem interpretedMatching :
    ShapeHornTest X ↔ MatchingTest (interpreted X) := by
  rw [interpreted_eq]
  exact shape_matching X

/-- Equivalently, extend the dependent section on each rectangle wall. -/
theorem hornWall : ShapeHornTest X ↔ WallExtension X :=
  (shape_horns X).trans ((a21_tests X).trans (wall_a22 X).symm)

/-- The family tested at the end of RS 5.16, with the horn inclusion
in the original shape syntax. The vertical boundary is arbitrary. -/
theorem tetrahedron (h : WallExtension X) :
    BoundaryTest (restriction (inclusion (hornInSimplex 3 2)) X) :=
  (hornWall X).mpr h 3 2 (by decide) (by decide)

end RSTT.Simplicial.Families
