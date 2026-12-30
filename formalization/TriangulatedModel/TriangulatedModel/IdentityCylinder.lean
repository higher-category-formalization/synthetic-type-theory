import TriangulatedModel.CylinderPath

/-!
# The identity display represents constant-base cylinders

Both directions of this calculation allow arbitrary parameters.
The forward map uncarries the path in the relative path display.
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



namespace Identity
open MonoidalCategory MonoidalClosed HomotopyPushout
variable {B E V W D X : Cubes.{u}}

variable (p : E ⟶ B) (a b : W ⟶ E) (h : a ≫ p = b ≫ p)
  (u : V ⟶ space p a b h)

abbrev trace := uncurry (u ≫ value p a b h)

theorem trace_end (e : Bool) :
    endPoint e _ ≫ trace p a b h u = u ≫ over p a b h ≫ (if e then b else a) := by
  apply (cancel_mono (Identity.singleton E)).mp
  have w : value p a b h ≫ (boundary p).π = over p a b h ≫ data p a b h := pullback.condition
  have r : value p a b h ≫ (pre (constant.map endInclusion)).app E =
      over p a b h ≫ endpoints a b := by
    rw [← π_pre p endInclusion,← Category.assoc,w,Category.assoc]
    exact congrArg (over p a b h ≫ ·) (pullback.lift_fst _ _ _)
  rw [← at_end,trace,curry_uncurry,evalAt_eq,Category.assoc,
    ← Category.assoc (value p a b h),r,Category.assoc,endpoints_pre,Category.assoc,Category.assoc]

theorem trace_base :
    trace p a b h u ≫ p =
      CartesianMonoidalCategory.snd weight _ ≫ u ≫ over p a b h ≫ a ≫ p := by
  have w : value p a b h ≫ (boundary p).π = over p a b h ≫ data p a b h := pullback.condition
  have r : value p a b h ≫ (exp pathWeight).map p =
      over p a b h ≫ (a ≫ p) ≫ still pathWeight B := by
    rw [← π_post p endInclusion,← Category.assoc,w,Category.assoc]
    exact congrArg (over p a b h ≫ ·) (pullback.lift_snd _ _ _)
  apply curry_injective
  rw [curry_natural_right,trace,curry_uncurry,Category.assoc]
  change _ ≫ value p a b h ≫ (exp pathWeight).map p = _
  rw [r,still,← curry_natural_left,← curry_natural_left,← curry_natural_left,
    CartesianMonoidalCategory.whiskerLeft_snd,CartesianMonoidalCategory.whiskerLeft_snd_assoc,
    CartesianMonoidalCategory.whiskerLeft_snd_assoc]

theorem trace_ext {v : V ⟶ space p a b h}
    (c : trace p a b h u = trace p a b h v) (e : u ≫ over p a b h = v ≫ over p a b h) :
    u = v := by
  have z := congrArg curry c
  rw [trace,trace,curry_uncurry,curry_uncurry] at z
  exact pullback.hom_ext z e

variable (k : V ⟶ W) (c : weight ⊗ V ⟶ E)

theorem pack_exists (l : endPoint false _ ≫ c = k ≫ a) (r : endPoint true _ ≫ c = k ≫ b)
    (w : c ≫ p = CartesianMonoidalCategory.snd weight _ ≫ k ≫ a ≫ p) :
    ∃ v : V ⟶ space p a b h, trace p a b h v = c ∧ v ≫ over p a b h = k := by
  have e : curry c ≫ (boundary p).π = k ≫ data p a b h := by
    apply (boundary p).isPullback.hom_ext
    · rw [Category.assoc,π_pre,at_boundary,l,r,Category.assoc]
      change _ = _ ≫ data p a b h ≫ pullback.fst _ _
      rw [data,pullback.lift_fst]
      apply endpoints_ext
      intro e
      rw [Category.assoc,endpoints_pre,endpoints_pre]
      cases e <;> exact Category.assoc _ _ _
    · rw [Category.assoc,π_post,Category.assoc]
      change curry c ≫ (ihom weight).map p = _ ≫ data p a b h ≫ pullback.snd _ _
      rw [← curry_natural_right,w,data,pullback.lift_snd,still,
        ← curry_natural_left,← curry_natural_left,CartesianMonoidalCategory.whiskerLeft_snd,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc]
  refine ⟨pullback.lift (curry c) k e,?_,pullback.lift_snd _ _ _⟩
  rw [trace,value,pullback.lift_fst,uncurry_curry]

end Identity
end RSTT.Triangulated
