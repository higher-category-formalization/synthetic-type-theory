import TriangulatedModel.BinaryChange
import TriangulatedModel.BinaryAt
import TriangulatedModel.VariableCone

/-!
# Evaluating variables in a slice

A variable function gives an actual map after pulling its source
and target to the parameter. Substitution of a named morphism
recovers its base change.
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


namespace HomotopyPushout
open Universe Universe.Split
variable {B : Cubes.{u}} {A X Y Z : Over B}

namespace Binary
open Section

open Substitution
open VariableGlue (liftBase)

variable {K H : Over B} (f : X ⟶ Y) (e : K ⟶ maps X Y)
def quoted (K : Over B) : K ⟶ maps X Y :=
  (adj X).homEquiv K Y (snd X K ≫ f)

def eval : pullback K.hom X.hom ⟶ Y.left :=
  (((adj X).homEquiv K Y).symm e).left

theorem eval_over : eval e ≫ Y.hom = second K X ≫ X.hom :=
  Over.w _

theorem eval_change (j : H ⟶ K) :
    changeBase j X ≫ eval e = eval (j ≫ e) :=
  congrArg (fun t => Over.Hom.left t) (((adj X).homEquiv_naturality_left_symm j e).symm)

theorem eval_quoted (K : Over B) :
    eval (quoted f K) = second K X ≫ f.left :=
  congrArg (fun t => Over.Hom.left t)
    (((adj X).homEquiv K Y).symm_apply_apply (snd X K ≫ f))

theorem quoted_change (j : H ⟶ K) : j ≫ quoted f K = quoted f H := by
  apply ((adj X).homEquiv _ _).symm.injective
  apply Over.OverMorphism.ext
  change eval (j ≫ quoted f K) = eval (quoted f H)
  rw [← eval_change,eval_quoted,eval_quoted,← Category.assoc,change_second]

def useMap : arg K X ⟶ arg K Y :=
  Over.homMk (pullback.lift (first K X) (eval e)
    (by rw [eval_over]; exact pullback.condition)) (pullback.lift_fst _ _ _)

theorem apply_eval : (useMap e).left ≫ second K Y = eval e := pullback.lift_snd _ _ _

theorem selected (W : Over K.left)
    (h : liftBase (K := K) W ≫ e = quoted f (VariableGlue.forget W)) :
    sub W (useMap e) = sub W (arrow K f) := by
  let p := arg K X
  let s := second W p
  let v := first W p
  let j := liftBase (K := K) W
  let u := (change_square j X).lift v s (show v ≫ j.left = s ≫ first K X from pullback.condition)
  have w : u ≫ changeBase j X = s := (change_square j X).lift_snd _ _ _
  have q : s ≫ eval e = s ≫ second K X ≫ f.left := by
    have a : changeBase j X ≫ eval e = changeBase j X ≫ second K X ≫ f.left := by
      rw [eval_change,show j ≫ e = _ from h,eval_quoted,← Category.assoc,change_second]
    rw [← w,Category.assoc,Category.assoc,a]
  apply pullback.hom_ext
  · rw [act_first,act_first]
  · rw [act_second,act_second]
    apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc s]
      exact congrArg (s ≫ ·) ((Over.w (useMap e)).trans (Over.w (arrow K f)).symm)
    · change (s ≫ (useMap e).left) ≫ second K Y = (s ≫ sub K f) ≫ second K Y
      rw [Category.assoc,apply_eval,Category.assoc s,act_second]
      exact q

end Binary
end HomotopyPushout
end RSTT.Triangulated
