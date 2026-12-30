import TriangulatedModel.StrictMapTests

/-!
# Iterated tests and the projection of a dependent sum

Powers can also be taken successively, in the order used by
the flat-parameter syntax. For a display the conclusion gives
a section, and admits extension of prescribed partial sections.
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


theorem power_fibrant (X : Cubes.{u}) [IsFibrant X] (n : ℕ) :
    IsFibrant ((Tiny.P n).obj X) := by
  induction n generalizing X with
  | zero => exact ‹IsFibrant X›
  | succ n ih =>
    have : IsFibrant ((ihom interval).obj X) :=
      preserve_fibrant (Simplicial.hom_quillen interval) X
    have : IsFibrant (power.obj X) :=
      isFibrant_of_fibration ((cylinder.rightAdjointUniq Flat.ordinary).hom.app X)
    exact ih (power.obj X)

def iterated (n : ℕ) :=
  let _ := power_fibrant X n
  let _ := power_fibrant Y n
  Passed ((Tiny.P n).map f)

theorem iterated_iff :
    WeakEquivalence f ↔ ∀ n, iterated f n := by
  rw [RSTT.Triangulated.separate]
  refine forall_congr' fun n => ?_
  have := power_fibrant X n
  have := power_fibrant Y n
  exact (flat_weak _).trans (criterion ((Tiny.P n).map f)).symm

theorem internal_iff :
    Flat.Invertible f ↔ ∀ n, iterated f n :=
  (Flat.internal f).trans (iterated_iff f)

variable (D : Family X)

def covers :=
  let _ := D.total_fibrant
  ∀ n, iterated D.projection n

theorem complete (h : covers D) : trivialFibrations _ D.projection := by
  have := D.total_fibrant
  exact (mem_trivialFibrations_iff _).mpr ⟨inferInstance,(iterated_iff _).mpr h⟩

theorem extend (h : covers D) {Z : Cubes.{u}} (i : Z ⟶ X) [Mono i]
    (z : (D.pull i).Value) : ∃ x : D.Value, substitute x i = z := by
  have : Cofibration i := (cof_iff i).mpr inferInstance
  have := (mem_trivialFibrations_iff _).mp (complete D h) |>.2
  have w : CommSq (D.pair i z) i D.projection (𝟙 X) :=
    ⟨(D.pair_projection i z).trans (Category.comp_id i).symm⟩
  refine ⟨⟨w.lift ≫ D.coord,?_⟩,?_⟩
  · rw [Category.assoc,D.square.w,← Category.assoc,w.fac_right,Category.id_comp]
  · apply Subtype.ext
    change i ≫ w.lift ≫ D.coord = z.val
    rw [← Category.assoc,w.fac_left,D.pair_coord]

theorem inhabit (h : covers D) : Nonempty D.Value :=
  let z : (D.pull (initial.to X)).Value := ⟨initial.to _,initialIsInitial.hom_ext _ _⟩
  ⟨(extend D h (initial.to X) z).choose⟩

end Closed

end World
end StrictFlat
end Context
end RSTT.Triangulated
