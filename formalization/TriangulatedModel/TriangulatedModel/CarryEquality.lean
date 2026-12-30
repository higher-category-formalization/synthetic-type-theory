import TriangulatedModel.DependentAction

/-!
# Equality after transport

The comparison target is the vertical identity display between
the transported source and the given endpoint. Its evaluation on
a reflexive lift is reflexivity in that identity type.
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


namespace HomotopyPushout.Transport
open MonoidalClosed Identity
variable {B E D : Cubes.{u}} (p : E ⟶ B) (q : D ⟶ E)

variable (c : Carry p q)
abbrev carried := frame p q ≫ c.val

theorem carried_base : carried p q c ≫ q = endpoint p q ≫ q := by
  rw [carried,Category.assoc,c.over,frame_base]

variable {W : Cubes.{u}} (d : W ⟶ Frame p q)

theorem same_base :
    (d ≫ carried p q c) ≫ q = (d ≫ endpoint p q) ≫ q := by
  rw [Category.assoc,carried_base,Category.assoc]

theorem fixed_data :
    d ≫ Route.problemAt p q (fixed p q c) =
      Identity.data q (d ≫ carried p q c) (d ≫ endpoint p q) (same_base p q c d) := by
  unfold Identity.data
  apply (boundary q).isPullback.hom_ext
  · rw [Category.assoc]
    change d ≫ _ ≫ pullback.fst _ _ = _ ≫ pullback.fst _ _
    rw [Route.problemAt,pullback.lift_fst,pullback.lift_fst]
    apply endpoints_ext
    intro v
    rw [Category.assoc,endpoints_pre,endpoints_pre,← Category.assoc d]
    cases v <;> rfl
  · rw [Category.assoc]
    change d ≫ _ ≫ pullback.snd _ _ = _ ≫ pullback.snd _ _
    rw [Route.problemAt,pullback.lift_snd,pullback.lift_snd,
      same_base,Category.assoc d]
    change d ≫ frame p q ≫ tip p q ≫ still pathWeight E =
      (d ≫ endpoint p q ≫ q) ≫ still pathWeight E
    rw [← Category.assoc (frame p q),frame_base,Category.assoc,Category.assoc,Category.assoc]

abbrev equality :=
  space q (d ≫ carried p q c) (d ≫ endpoint p q) (same_base p q c d)
abbrev equalityOver :=
  over q (d ≫ carried p q c) (d ≫ endpoint p q) (same_base p q c d)
abbrev equalityPath :=
  value q (d ≫ carried p q c) (d ≫ endpoint p q) (same_base p q c d)

theorem equality_square :
    IsPullback (pullback.lift (equalityPath p q c d) (equalityOver p q c d ≫ d)
      (show equalityPath p q c d ≫ (boundary q).π =
        (equalityOver p q c d ≫ d) ≫ Route.problemAt p q (fixed p q c)
        by rw [Category.assoc,fixed_data]; exact pullback.condition))
      (equalityOver p q c d) (EqAfter p q c).hom d := by
  apply IsPullback.of_right _ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback (boundary q).π (Route.problemAt p q (fixed p q c)))
  rw [pullback.lift_fst,fixed_data]
  exact IsPullback.of_hasPullback _ _

variable (a : Action p q c)

abbrev actionPath :=
  a.map.left ≫ Route.path p q (fixed p q c)

theorem action_data : actionPath p q c a ≫ (boundary q).π =
    Identity.data q ((Lift p q).hom ≫ carried p q c) ((Lift p q).hom ≫ endpoint p q)
      (same_base p q c (Lift p q).hom) := by
  have t : Route.path p q (fixed p q c) ≫ (boundary q).π =
      (EqAfter p q c).hom ≫ Route.problemAt p q (fixed p q c) := pullback.condition
  rw [actionPath,Category.assoc,t,← Category.assoc,Over.w,fixed_data]

theorem action_beta :
    Route.constantPath (along_based p q) ≫ actionPath p q c a = still pathWeight D := by
  rw [actionPath,← Category.assoc,a.beta,Route.constantPath_value]

end HomotopyPushout.Transport
end RSTT.Triangulated
