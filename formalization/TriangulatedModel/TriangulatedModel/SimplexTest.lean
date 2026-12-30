import TriangulatedModel.SimplexShape
import TriangulatedModel.StrictMapTests

/-!
# A7 using the split descending simplex

The dimension can be arbitrary. Test the reflection unit
by internal hom out of the closed nested sum, evaluating
the modal mapping term on this very function space.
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


namespace Context.A2.Clipped
open RSTT.Triangulated.Simplicial


open StrictFlat.World
variable {X Y : Cubes.{u}} [IsFibrant X] [IsFibrant Y]
    (f : X ⟶ Y) (n : ℕ)

omit [IsFibrant X] in
theorem unit_chain (R : Resolution X) :
    WeakEquivalence ((mapping (closed n)).map R.unit) :=
  Simplicial.iso_weak R.unit (identify n).symm (simplex_maps R n)

local instance maps_fibrant (K : Cubes.{u}) :
    IsFibrant ((ihom K).obj X) := preserve_fibrant (Simplicial.hom_quillen K) X

def passes (R : Resolution X) :=
  let _ := R.fibrant
  Closed.Passed ((ihom (closed n)).map R.unit)

theorem axiom7 (R : Resolution X) : passes n R := by
  have := R.fibrant
  exact (Closed.criterion ((ihom (closed n)).map R.unit)).mpr (unit_chain n R)

theorem same_test :
    Closed.Passed ((ihom (closed n)).map f) ↔
      Closed.Passed ((ihom (Flat.simplex n)).map f) := by
  rw [Closed.criterion,Closed.criterion]
  exact ⟨Simplicial.iso_weak f (identify n),Simplicial.iso_weak f (identify n).symm⟩

end Context.A2.Clipped
end RSTT.Triangulated
