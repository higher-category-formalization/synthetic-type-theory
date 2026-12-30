import TriangulatedModel.StrictCubeLifts

/-!
# An embedding is detected by existence of lifts of cube vertices

The internal witness that the fibers are propositions turns
surjectivity into triviality. Conversely a global section lifts
every horizontal cube, including the case of zero dimensions.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


namespace Context
open ModeAction
namespace StrictFlat

namespace World.Closed

variable {X : Cubes.{u}} [IsFibrant X] (D : Family X)

def Mere :=
  ∃ d : X ⟶ (Truncation.mere D.d.p).left, d ≫ (Truncation.mere D.d.p).hom = D.name

theorem test_of_lifts (m : Mere D) (h : CubicalLifts D.projection) : covers D := by
  obtain ⟨d,e⟩ := m
  have := covers_all D.projection h
  have t := Truncation.trivial D.d.p D.square d e D.projection D.coord D.square.w
  have := D.total_fibrant
  exact (iterated_iff D.projection).mp ((mem_trivialFibrations_iff _).mp t).2

omit [IsFibrant X] in
theorem lifts_of_value (s : D.Value) : CubicalLifts D.projection := by
  intro n y
  refine ⟨((D.graph s).app (op (Shape.cube n))).app (op ⦋0⦌) y,?_⟩
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app (D.graph_projection s) (op (Shape.cube n)))
      (op ⦋0⦌)) y

theorem section_iff (m : Mere D) :
    Nonempty D.Value ↔ CubicalLifts D.projection :=
  ⟨fun ⟨s⟩ => lifts_of_value D s,fun h => inhabit D (test_of_lifts D m h)⟩

theorem raw_tests_iff (m : Mere D) :
    covers D ↔ CubicalLifts D.projection :=
  ⟨fun h => (section_iff D m).mp (inhabit D h),test_of_lifts D m⟩

end World.Closed
end StrictFlat
end Context
end RSTT.Triangulated
