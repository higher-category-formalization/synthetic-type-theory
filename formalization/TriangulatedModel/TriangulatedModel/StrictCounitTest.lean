import TriangulatedModel.StrictIterated

/-!
# The discreteness test with the same open assignment

Use the identity assignment on the source in the three-atom signature for the
derived counit. Both sides of the test refer to actual maps
of fibrant objects and their internal invertibility displays.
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

namespace World
open RSTT.ModalSTT
set_option maxRecDepth 4500
set_option maxHeartbeats 1100000

namespace Closed
variable {X Y : Cubes.{u}} [IsFibrant X] [IsFibrant Y] (f : X ⟶ Y)


def counitTest (X : Cubes.{u}) [IsFibrant X] :=
  ∃ t : (empty.motive (parameter X)).Value,
    eval (assign (𝟙 X)) (ModalSTT.Raw.extract .empty source) =
      .m (empty.extend (box X)) _ t ∧ Flat.Invertible t.val

theorem passes5 : counitTest X ↔ Flat.Invertible (Flat.constant X) := by
  have e : eval (assign (𝟙 X)) (ModalSTT.Raw.extract .empty source) =
      .m (empty.extend (box X)) _ (empty.counit (parameter X)) :=
    eval_extract empty (parameter X) run_empty rfl
  rw [← axiom5]
  constructor
  · rintro ⟨t,k,h⟩
    rw [e] at k
    cases k
    exact h
  · exact fun h => ⟨_,e,h⟩

end Closed

end World
end StrictFlat
end Context
end RSTT.Triangulated
