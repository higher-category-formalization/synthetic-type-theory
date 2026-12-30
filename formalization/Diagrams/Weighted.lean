import Weighted.Filtration
import Weighted.Matching
import Weighted.Shapes
import Simplicial.Comparison
import Foundation.RSTT.Simplicial.Segal.Anodyne

/-!
# Weighted limits and the lifting tests of RS A.21

Both sides are expressed by explicit horn, boundary and matching maps.
The comparison of these tests uses no model category axioms.
-/
namespace RSTT.Simplicial.Transfer.Weighted
open Double
universe u v

variable (X : Double.{u})

/-- Use the inclusion field of Foundation's actual proof of 5.20.
The assumption is a provider of relative extensionality instances
for the boundary of the horizontal simplex. -/
def comparePushoutRight (m : Nat) (ax : Segal.InnerAnodyne.Provides (boundary m) (simplex m)) :
    Square (generator m) (inclusion (Segal.InnerAnodyne.pushoutRight
      (boundaryInSimplex m) Segal.InnerAnodyne.horn ax).inclusion) :=
  compare520At m (Segal.InnerAnodyne.pushoutRight
    (boundaryInSimplex m) Segal.InnerAnodyne.horn ax).inclusion

/-- The test of A.20 using all the actual Foundation horn inclusions. -/
def ShapeHornTest : Prop :=
  ∀ m (j : Fin (m+1)), 0 < j.val → j.val < m →
    BoundaryTest (restriction (inclusion (hornInSimplex m j)) X)

theorem shape_horns : ShapeHornTest X ↔ HornTest X := by
  have e (m : Nat) (j : Fin (m+1)) :
      BoundaryTest (restriction (inclusion (hornInSimplex m j)) X) ↔
        BoundaryTest (restriction (hornPart j).into X) :=
    invariant (restrictSquare (Faces.except j).square X)
  exact ⟨fun h m j a b => (e m j).mp (h m j a b),
    fun h m j a b => (e m j).mpr (h m j a b)⟩

/-- A.21 expressed using weighted relative matching maps. -/
theorem a21_matching : HornTest X ↔ MatchingTest (Double.a22 X) :=
  (a21_tests X).trans (matching_test _).symm

/-- The same equivalence using the concrete shape inclusions on both sides. -/
theorem shape_matching : ShapeHornTest X ↔ MatchingTest (Double.rs55 X) :=
  (shape_horns X).trans ((rs55_tests X).trans (matching_test _).symm)

/-- The two families of weighted tests, both formed with RSTT shapes. -/
theorem shape_generators :
    ShapeHornTest X ↔ ∀ m, BoundaryTest (restriction (rs520 m) X) :=
  (shape_horns X).trans ((rs55_tests X).trans (rs55_rs520 X))

/-- Ordinary nerves satisfy all these tests, starting with the inverse
on powers in the Simplicial package. -/
theorem nerve (C : Cat.{u,v}) : ShapeHornTest C.object :=
  (shape_horns C.object).mpr ((rs55_tests C.object).mpr C.rs55Test)

end RSTT.Simplicial.Transfer.Weighted
