import TriangulatedModel.CarryEquality

/-!
# Naming a path with displayed endpoints

An interval map in the base and two displayed endpoints determine
a point of the universal context. A lift into the motive determines
a point of its geometric display.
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

open MonoidalCategory

variable {W : Cubes.{u}}

theorem frame_ext {x y : W ⟶ Frame p q}
    (h : x ≫ initialValue p q = y ≫ initialValue p q)
    (k : x ≫ endpoint p q = y ≫ endpoint p q) (l : x ≫ route p q = y ≫ route p q) :
    x = y := by
  apply pullback.hom_ext _ k
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc]
    exact h
  · have := curve_mono p
    apply (cancel_mono (curve p)).mp
    simp only [Category.assoc]
    exact l

variable (x : W ⟶ Path p) (u v : W ⟶ D)
    (l : u ≫ q = x ≫ Contracts.src p) (r : v ≫ q = x ≫ Contracts.tgt p)

def pose (l : u ≫ q = x ≫ Contracts.src p) (r : v ≫ q = x ≫ Contracts.tgt p) :
    W ⟶ Frame p q :=
  pullback.lift (pullback.lift u x l) v (by
    rw [tip,← Category.assoc]
    exact (congrArg (· ≫ Contracts.tgt p) (pullback.lift_snd _ _ _)).trans r.symm)

theorem pose_frame :
    pose p q x u v l r ≫ frame p q = pullback.lift u x l :=
  pullback.lift_fst _ _ _

theorem pose_start : pose p q x u v l r ≫ initialValue p q = u := by
  rw [initialValue,← Category.assoc,pose_frame]
  exact pullback.lift_fst _ _ _

theorem pose_end : pose p q x u v l r ≫ endpoint p q = v := pullback.lift_snd _ _ _

theorem pose_route : pose p q x u v l r ≫ route p q = x ≫ curve p := by
  rw [route,← Category.assoc,pose_frame,← Category.assoc]
  exact congrArg (· ≫ curve p) (pullback.lift_snd _ _ _)

theorem track_iff (d : W ⟶ Frame p q) (k : weight ⊗ W ⟶ D) :
    curry k ≫ (boundary q).π = d ≫ Route.problemAt p q (along p q) ↔
      endPoint false W ≫ k = d ≫ initialValue p q ∧
      endPoint true W ≫ k = d ≫ endpoint p q ∧
      curry (k ≫ q) = d ≫ route p q := by
  rw [Route.criterion,at_end,at_end,
    cancel_mono (Identity.singleton D),cancel_mono (Identity.singleton D),curry_natural_right]
  rfl

theorem path_iff (d : W ⟶ Frame p q) (k : W ⟶ (exp pathWeight).obj D) :
    k ≫ (boundary q).π = d ≫ Route.problemAt p q (along p q) ↔
      k ≫ evalAt false D = (d ≫ initialValue p q) ≫ Identity.singleton D ∧
      k ≫ evalAt true D = (d ≫ endpoint p q) ≫ Identity.singleton D ∧
      k ≫ (exp pathWeight).map q = d ≫ route p q :=
  Route.criterion p q (along p q) _ _

theorem pose_lift (d : W ⟶ Frame p q) (k : weight ⊗ W ⟶ D)
    (u : endPoint false W ≫ k = d ≫ initialValue p q)
    (v : endPoint true W ≫ k = d ≫ endpoint p q)
    (e : curry (k ≫ q) = d ≫ route p q) :
    ∃! a : W ⟶ (Lift p q).left, a ≫ (Lift p q).hom = d ∧
      a ≫ Route.path p q (along p q) = curry k := by
  let h := (track_iff p q d k).mpr ⟨u,v,e⟩
  refine ⟨pullback.lift _ _ h,⟨pullback.lift_snd _ _ _,pullback.lift_fst _ _ _⟩,?_⟩
  rintro a ⟨s,t⟩
  exact pullback.hom_ext (t.trans (pullback.lift_fst _ _ _).symm)
    (s.trans (pullback.lift_snd _ _ _).symm)

end HomotopyPushout.Transport
end RSTT.Triangulated
