import TriangulatedModel.StrictPointTest
import TriangulatedModel.StrictDiscrete
import TriangulatedModel.CrispTerms

/-!
# The same lifting test over a resolved box

The annotated variable uses the raw context. The resolved
box carries the evaluated eliminator as its structure map.
Every chosen lift of the former extends to the latter,
without any mere-fiber hypothesis.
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
open MonoidalCategory


variable {X Y : Cubes.{u}} (n : ℕ)

theorem powers_fibration (f : X ⟶ Y) [h : Fibration f] :
    Fibration ((Tiny.P n).map f) := by
  induction n generalizing X Y with
  | zero => exact h
  | succ n ih =>
    have := Crisp.interval_fib f
    exact ih (power.map f)

variable [IsFibrant X] (D : Family X)

local instance : IsFibrant ((Tiny.P n).obj X) := power_fibrant _ _

abbrev boxedLift :=
  {v : (box ((Tiny.P n).obj X)).total ⟶ (Tiny.P n).obj D.total //
    v ≫ (Tiny.P n).map D.projection = actual ((Tiny.P n).obj X)}

def restrictLift (t : boxedLift n D) : (testPoint n D).Value :=
  (assembleEquiv n D).symm ⟨(resolved ((Tiny.P n).obj X)).into ≫ t.val,
    by rw [Category.assoc,t.2,beta]⟩

theorem lift_all (t : (testPoint n D).Value) :
    ∃ v : boxedLift n D,
      (resolved ((Tiny.P n).obj X)).into ≫ v.val = assemble n D t := by
  have := powers_fibration n D.projection
  let A := (Tiny.P n).obj X
  have : Cofibration (resolved A).into := (cof_iff _).mpr inferInstance
  have s : CommSq (assemble n D t) (resolved A).into ((Tiny.P n).map D.projection)
      (actual A) :=
    ⟨(lifting n D t).trans (beta _).symm⟩
  exact ⟨⟨s.lift,s.fac_right⟩,s.fac_left⟩

theorem restrictLift_surjective : Function.Surjective (restrictLift n D) := by
  intro t
  obtain ⟨w,e⟩ := lift_all n D t
  refine ⟨w,(assembleEquiv n D).injective ?_⟩
  rw [restrictLift,Equiv.apply_symm_apply]
  exact Subtype.ext e

def onBoxes := ∀ n, Nonempty (boxedLift n D)

theorem onBoxes_iff : onBoxes D ↔ onCubes D :=
  ⟨fun h n => (h n).map (restrictLift n D),
    fun h n => ⟨(lift_all n D (h n).some).choose⟩⟩

theorem tests_from_boxes (h : Mere D) : onBoxes D ↔ covers D :=
  (onBoxes_iff D).trans (coordinates_iff D h)

end World.Closed
end StrictFlat
end Context
end RSTT.Triangulated
