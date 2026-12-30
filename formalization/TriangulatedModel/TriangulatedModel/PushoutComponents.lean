import TriangulatedModel.PushoutEquivalence

/-!
# Evaluating the three components of restriction

The path used for dependent action is the given section evaluated
along the actual cylinder. The third component has the identity
type after transport at the two indicated branch values.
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


namespace Branches
open Section Transport MonoidalClosed MonoidalCategory
variable (f : A ⟶ X) (g : A ⟶ Y) (Q : CylinderCone (rawSum f g))
  (M : Over Q.q.left)

variable (c : Carry Q.q.hom M.hom) (a : Action Q.q.hom M.hom c)
    {K : Over B} (h : K ⟶ allSections M)

theorem unpack_evaluated :
    unpack f g Q M (h ≫ evaluated f g Q M) = restrictData f g Q M K h := by
  rw [evaluated,← Category.assoc,rearrange_apply,transfer_value]
  rfl

abbrev projected := Family.base (label f g Q M) (EqAfter Q.q.hom M.hom c)

theorem first_pair :
    (h ≫ restriction f g Q M c a) ≫ projected f g Q M c =
      (h ≫ evaluated f g Q M) ≫ sides f g Q M := by
  rw [restriction,Category.assoc,Category.assoc,comparison,projected,Family.applyMap_base]
  rfl

theorem left_value :
    ((h ≫ restriction f g Q M c a) ≫ projected f g Q M c) ≫ l f g Q M =
      h ≫ Section.restrict (inl f g Q) M := by
  rw [first_pair]
  exact (congrArg Datum.l (unpack_evaluated f g Q M h)).trans (restrict_left f g Q M K h)

theorem right_value :
    ((h ≫ restriction f g Q M c a) ≫ projected f g Q M c) ≫ r f g Q M =
      h ≫ Section.restrict (inr f g Q) M := by
  rw [first_pair]
  exact (congrArg Datum.r (unpack_evaluated f g Q M h)).trans (restrict_right f g Q M K h)

abbrev jointLift := morph f g Q M (h ≫ evaluated f g Q M)
abbrev jointFrame := changeBase ((h ≫ evaluated f g Q M) ≫ sides f g Q M) A ≫ label f g Q M

theorem lift_frame :
    jointLift f g Q M h ≫ (Lift Q.q.hom M.hom).hom = jointFrame f g Q M h :=
  Family.read_over _ _ _

theorem lift_value :
    jointLift f g Q M h ≫ Route.path Q.q.hom M.hom (along Q.q.hom M.hom) =
      curry ((unfoldCyl K A).hom ≫ sub K (joint f g ≫ Q.i) ≫ run M h) := by
  have e := (congrArg Datum.track (unpack_evaluated f g Q M h)).trans
    (restrict_track f g Q M K h)
  exact (curry_uncurry _).symm.trans (congrArg (fun z => curry z) e)

abbrev jointResult := Family.read (label f g Q M) (EqAfter Q.q.hom M.hom c)
    (h ≫ restriction f g Q M c a)

theorem action_value :
    jointResult f g Q M c a h = jointLift f g Q M h ≫ a.map.left := by
  rw [jointResult,restriction,← Category.assoc,comparison,Family.applyMap_value]

theorem transported :
    (jointResult f g Q M c a h ≫
      Route.path Q.q.hom M.hom (Transport.fixed Q.q.hom M.hom c)) ≫
      (Identity.boundary M.hom).π =
      Identity.data M.hom (jointFrame f g Q M h ≫ carried _ _ c)
        (jointFrame f g Q M h ≫ endpoint _ _) (same_base _ _ c _) := by
  have e : Route.path Q.q.hom M.hom (Transport.fixed Q.q.hom M.hom c) ≫
      (Identity.boundary M.hom).π = (EqAfter Q.q.hom M.hom c).hom ≫
        Route.problemAt Q.q.hom M.hom (Transport.fixed Q.q.hom M.hom c) := pullback.condition
  have t : jointResult f g Q M c a h ≫ (EqAfter Q.q.hom M.hom c).hom =
      jointFrame f g Q M h := by rw [action_value,Category.assoc,Over.w,lift_frame]
  rw [Category.assoc,e,← Category.assoc,t,Transport.fixed_data]

theorem joint_left :
    jointFrame f g Q M h ≫ initialValue Q.q.hom M.hom =
      sub K f ≫ Section.read _ _ (h ≫ Section.restrict (inl f g Q) M) := by
  have e : ((h ≫ evaluated f g Q M) ≫ sides f g Q M) ≫ l f g Q M =
      h ≫ Section.restrict (inl f g Q) M :=
    (congrArg Datum.l (unpack_evaluated f g Q M h)).trans (restrict_left f g Q M K h)
  rw [jointFrame,label_start,e]

theorem joint_right :
    jointFrame f g Q M h ≫ endpoint Q.q.hom M.hom =
      sub K g ≫ Section.read _ _ (h ≫ Section.restrict (inr f g Q) M) := by
  have e : ((h ≫ evaluated f g Q M) ≫ sides f g Q M) ≫ r f g Q M =
      h ≫ Section.restrict (inr f g Q) M :=
    (congrArg Datum.r (unpack_evaluated f g Q M h)).trans (restrict_right f g Q M K h)
  rw [jointFrame,label_end,e]

theorem joint_route :
    jointFrame f g Q M h ≫ route Q.q.hom M.hom =
      curry (weight ◁ second K A ≫ pathMap f g Q) :=
  label_curve _ _ _ _ _

end Branches
end HomotopyPushout
end RSTT.Triangulated
