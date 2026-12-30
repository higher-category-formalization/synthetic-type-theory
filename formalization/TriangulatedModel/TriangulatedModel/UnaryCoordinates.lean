import TriangulatedModel.StrictBoxLift
import TriangulatedModel.StrictMere
import TriangulatedModel.UnaryDecoded

/-!
# Descent of the unary comparison from fresh flat cubes

First prove that the comparison has mere fibers without
assuming its invertibility. Prove locality after evaluating
the fresh cube in its ordinary coordinates. Assemble the
tests and use detection to form a single dependent term.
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

namespace Unary
open Universe.Split


open World.Closed
variable (X : Cubes.{u+1})

abbrev comparison :=
  constant (condition (generic X)) (modelAt (generic X))

def readProof : (family X).total ⟶ Fibers.isEquiv (comparison X) :=
  ((predicate (generic X)).comparison (predicate_small (generic X))).inv ≫
    (predicate (generic X)).coord

theorem presents :
    IsPullback (readProof X) (family X).projection (Fibers.proof (comparison X)) (𝟙 _) := by
  let L := predicate (generic X)
  let e := L.comparison (predicate_small (generic X))
  have s : IsPullback e.inv (family X).projection L.projection (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by
      rw [Category.comp_id]
      exact (congrArg (e.inv ≫ ·) (L.comparison_projection (predicate_small (generic X))).symm).trans
        (e.inv_hom_id_assoc _)⟩
  have t := s.paste_horiz L.square
  rw [Category.id_comp] at t
  exact t

theorem mere : Mere (family X) :=
  mere_of_equiv _ (comparison X) (presents X)

variable (n : ℕ)

abbrev argumentAt := evaluate n (site X).total

theorem on_cube :
    WeakEquivalence ((act (comparison X)).app (Over.mk (argumentAt X n))).left := by
  have : IsIso (comparison X) := const_iso _ _
  have : IsIso (comparison X).left := (Over.forget _).map_isIso (comparison X)
  exact Fibers.total _ _

def witnessAt : (testPoint n (family X)).Value := by
  let h := (Fibers.detects (comparison X) (argumentAt X n)).mpr (on_cube X n)
  let w := h.choose
  have e : w ≫ Fibers.proof (comparison X) = argumentAt X n := h.choose_spec
  let s := (presents X).lift w (argumentAt X n) (e.trans (Category.comp_id _).symm)
  have r : s ≫ (family X).projection = argumentAt X n := (presents X).lift_snd _ _ _
  exact ⟨s ≫ (family X).coord,by
    change (_ ≫ _) ≫ (family X).d.p = argumentAt X n ≫ (family X).name
    rw [Category.assoc,(family X).square.w,← Category.assoc,r]⟩

theorem at_points : onCubes (family X) :=
  fun n => ⟨witnessAt X n⟩

variable [IsFibrant X]

local instance : IsFibrant (site X).total := (site X).total_fibrant

theorem boxes : onBoxes (family X) :=
  (onBoxes_iff _).mpr (at_points X)

theorem from_points : covers (family X) :=
  (tests_from_boxes (family X) (mere X)).mp (boxes X)

def byDescent : ((site X).pi (family X)).Value :=
  (site X).lam _ (inhabit _ (from_points X)).some

end Unary
end StrictFlat
end Context
end RSTT.Triangulated
