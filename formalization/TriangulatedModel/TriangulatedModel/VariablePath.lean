import TriangulatedModel.RestrictionAt
import TriangulatedModel.CylinderTriples

/-!
# A variable path between the images in the pushout

The path is a first-class parameter. Compute its endpoints and
its image in the base, including its substitution law. The canonical
section is induced by the original cylinder.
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

namespace VariableGlue
open MonoidalCategory MonoidalClosed Section
variable (f : A ⟶ X) (g : A ⟶ Y) (Q : Replacement (rawSum f g))
  {K L : Over B}

abbrev atPoint := Over.mk (Identity.over Q.q.hom (src f g Q) (tgt f g Q) (path_over f g Q))
abbrev paths := allSections (X := A) (atPoint f g Q)

variable (e : K ⟶ paths f g Q)

abbrev tracePath := run (atPoint f g Q) e ≫
  Identity.value Q.q.hom (src f g Q) (tgt f g Q) (path_over f g Q)

abbrev cylinder := uncurry (tracePath f g Q e)

theorem trace_boundary :
    tracePath f g Q e ≫ (Identity.boundary Q.q.hom).π =
      second K A ≫ Identity.data Q.q.hom (src f g Q) (tgt f g Q) (path_over f g Q) := by
  have eq : Identity.value Q.q.hom (src f g Q) (tgt f g Q) (path_over f g Q) ≫
      (Identity.boundary Q.q.hom).π =
      (atPoint f g Q).hom ≫ Identity.data Q.q.hom (src f g Q) (tgt f g Q) (path_over f g Q) :=
    pullback.condition
  rw [tracePath,Category.assoc,eq,← Category.assoc,run_over]

theorem endpoint (b : Bool) :
    endPoint b _ ≫ cylinder f g Q e =
      second K A ≫ (if b then tgt f g Q else src f g Q) := by
  apply (cancel_mono (Identity.singleton Q.q.left)).mp
  have w := congrArg (· ≫ (Identity.boundary Q.q.hom).fst) (trace_boundary f g Q e)
  rw [Category.assoc,Identity.π_pre,Category.assoc] at w
  have z : tracePath f g Q e ≫ (pre (constant.map endInclusion)).app Q.q.left =
      second K A ≫ endpoints (src f g Q) (tgt f g Q) :=
    w.trans (congrArg (second K A ≫ ·) (pullback.lift_fst _ _ _))
  rw [← at_end,cylinder,curry_uncurry,Identity.evalAt_eq,← Category.assoc,z,
    Category.assoc,endpoints_pre,Category.assoc]

theorem base :
    cylinder f g Q e ≫ Q.q.hom =
      CartesianMonoidalCategory.snd weight _ ≫ first K A ≫ K.hom := by
  have w := congrArg (· ≫ (Identity.boundary Q.q.hom).snd) (trace_boundary f g Q e)
  rw [Category.assoc,Identity.π_post,Category.assoc] at w
  have z : tracePath f g Q e ≫ (exp pathWeight).map Q.q.hom =
      second K A ≫ (src f g Q ≫ Q.q.hom) ≫ still pathWeight B :=
    w.trans (congrArg (second K A ≫ ·) (pullback.lift_snd _ _ _))
  have k : src f g Q ≫ Q.q.hom = A.hom := Over.w (f ≫ inl f g Q)
  rw [k,← Category.assoc,← pullback.condition] at z
  apply curry_injective
  rw [curry_natural_right,cylinder,curry_uncurry]
  refine z.trans ?_
  rw [still,← curry_natural_left,CartesianMonoidalCategory.whiskerLeft_snd]

theorem reindex (j : L ⟶ K) :
    cylinder f g Q (j ≫ e) = weight ◁ changeBase j A ≫ cylinder f g Q e := by
  rw [cylinder,tracePath,run_natural,Category.assoc,uncurry_natural_left]

def chosen (K : Over B) : K ⟶ paths f g Q :=
  lift (atPoint f g Q) (second K A ≫ gluePath f g Q) (by
    change _ ≫ Identity.over _ _ _ _ = _
    rw [Category.assoc,gluePath_base,Category.comp_id])

theorem chosen_change (j : L ⟶ K) :
    j ≫ chosen f g Q K = chosen f g Q L := by
  apply run_ext
  rw [run_natural,chosen,chosen,run_lift,run_lift,← Category.assoc,change_second]

theorem chosen_value (K : Over B) :
    cylinder f g Q (chosen f g Q K) = weight ◁ second K A ≫ pathMap f g Q := by
  rw [cylinder,tracePath,chosen,run_lift,Category.assoc,gluePath_value,
    uncurry_natural_left,uncurry_curry]

end VariableGlue
end HomotopyPushout
end RSTT.Triangulated
