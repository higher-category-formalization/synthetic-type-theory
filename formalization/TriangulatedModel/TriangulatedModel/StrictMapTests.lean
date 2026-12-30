import TriangulatedModel.StrictMapTest

/-!
# Evaluation tests on cubes and simplices

The sole raw test is the same in every dimension. Its three
parameters are interpreted by the two mapping objects and the
induced map. The witness is a section of the internal predicate
on the actual evaluated arrow.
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


local instance hom_fibrant (K : Cubes.{u}) :
    IsFibrant ((ihom K).obj X) := preserve_fibrant (Simplicial.hom_quillen K) X

abbrev probe (K : Cubes.{u}) := Passed ((ihom K).map f)

theorem cube_iff :
    WeakEquivalence f ↔ ∀ n, probe f (represent (Shape.cube n)) := by
  rw [separate_maps]
  exact forall_congr' fun n => (criterion ((ihom _).map f)).symm

theorem axiom6 :
    Flat.Invertible f ↔ ∀ n, probe f (represent (Shape.cube n)) :=
  (Flat.internal f).trans (cube_iff f)

variable (R : Resolution X)

def simplexTest (n : ℕ) :=
  let _ := R.fibrant
  probe R.unit (Flat.simplex n)

theorem axiom7 (n : ℕ) : simplexTest R n := by
  have := R.fibrant
  exact (criterion ((ihom (Flat.simplex n)).map R.unit)).mpr (simplex_maps R n)

end Closed

end World
end StrictFlat
end Context
end RSTT.Triangulated
