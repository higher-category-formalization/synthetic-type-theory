import TriangulatedModel.PathOverDisplay

/-!
# Contractibility with a free endpoint

The endpoint of a given lift is determined by evaluation. This
identifies the total space over the two possible endpoints with the
pullback of the vertex problem for the motive.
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

namespace Route
variable (r : Route p q)

abbrev projection := forget p q r ≫ frame p q

theorem comm : path p q r ≫ (Identity.start q).π = projection p q r ≫ seed p q r := by
  have w := (criterion p q r (forget p q r) (path p q r)).mp pullback.condition
  apply (Identity.start q).isPullback.hom_ext
  · rw [Category.assoc,π_pre,Category.assoc]
    change _ = projection p q r ≫ seed p q r ≫ pullback.fst _ _
    rw [seed,pullback.lift_fst,projection,← Category.assoc]
    exact w.1.trans (by simp only [Category.assoc])
  · rw [Category.assoc,π_post,Category.assoc]
    change _ = projection p q r ≫ seed p q r ≫ pullback.snd _ _
    rw [seed,pullback.lift_snd,projection,Category.assoc]
    exact w.2.2

theorem free_square : IsPullback (path p q r) (projection p q r)
    (Identity.start q).π (seed p q r) := by
  refine IsPullback.mk' (comm p q r) ?_ ?_
  · intro W a b e h
    apply pullback.hom_ext e
    apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc]; exact h
    · apply (cancel_mono (Identity.singleton D)).mp
      have w := (criterion p q r (forget p q r) (path p q r)).mp pullback.condition
      change (a ≫ forget p q r ≫ endpoint p q) ≫ _ = (b ≫ forget p q r ≫ endpoint p q) ≫ _
      rw [Category.assoc a,Category.assoc b,← w.2.1,← Category.assoc,e,Category.assoc]
  · intro W g s h
    have l : g ≫ evalAt false D = (s ≫ r.first) ≫ Identity.singleton D := by
      have t := congrArg (· ≫ (Identity.start q).fst) h
      rw [Category.assoc,π_pre,Category.assoc] at t
      refine t.trans ?_
      change s ≫ seed p q r ≫ pullback.fst _ _ = _
      rw [seed,pullback.lift_fst,Category.assoc]
    have v : g ≫ (exp pathWeight).map q = s ≫ r.motion := by
      have t := congrArg (· ≫ (Identity.start q).snd) h
      rw [Category.assoc,π_post,Category.assoc] at t
      exact t.trans (congrArg (s ≫ ·) (pullback.lift_snd _ _ _))
    let d := (g ≫ evalAt true D) ≫ inv (Identity.singleton D)
    have ed : d ≫ Identity.singleton D = g ≫ evalAt true D := by
      unfold d
      rw [Category.assoc _ (inv _),IsIso.inv_hom_id,Category.comp_id]
    have b : s ≫ tip p q = d ≫ q := by
      apply (cancel_mono (Identity.singleton E)).mp
      have t : (exp pathWeight).map q ≫ evalAt true E =
          evalAt true D ≫ (exp (MonoidalCategoryStruct.tensorUnit SSet)).map q :=
        (pre (constant.map (Identity.vertex true))).naturality q
      rw [Category.assoc,← r.finish,← Category.assoc,← v,Category.assoc,t,← Category.assoc,
        ← ed,Category.assoc d,Identity.singleton,still_natural,Category.assoc d]
    let k := pullback.lift s d b
    have ks : k ≫ frame p q = s := pullback.lift_fst _ _ _
    have kd : k ≫ endpoint p q = d := pullback.lift_snd _ _ _
    have w : g ≫ (boundary q).π = k ≫ problemAt p q r := by
      apply (criterion p q r k g).mpr
      rw [← Category.assoc k,ks,kd,← Category.assoc k,ks]
      exact ⟨l,ed.symm,v⟩
    refine ⟨pullback.lift g k w,pullback.lift_fst _ _ _,?_⟩
    rw [projection,← Category.assoc]
    exact (congrArg (· ≫ frame p q) (pullback.lift_snd _ _ _)).trans ks

theorem trivial [Fibration q] : trivialFibrations _ (projection p q r) :=
  (trivialFibrations _).of_isPullback (free_square p q r) (problem_trivial _)

end Route
end HomotopyPushout.Transport
end RSTT.Triangulated
