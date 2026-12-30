import TriangulatedModel.FrameParameters

/-!
# The dependent action of an actual section

A section carries a path to a lift with both endpoints prescribed.
The universal action on that lift has the motive of based path
induction and reduces to reflexivity on the diagonal.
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

variable (s : E ⟶ D) (hs : s ≫ q = 𝟙 E)

theorem section_source (hs : s ≫ q = 𝟙 E) :
    (Contracts.src p ≫ s) ≫ q = 𝟙 (Path p) ≫ Contracts.src p := by
  rw [Category.assoc,hs,Category.comp_id,Category.id_comp]

theorem section_target (hs : s ≫ q = 𝟙 E) :
    (Contracts.tgt p ≫ s) ≫ q = 𝟙 (Path p) ≫ Contracts.tgt p := by
  rw [Category.assoc,hs,Category.comp_id,Category.id_comp]

abbrev onEnds (hs : s ≫ q = 𝟙 E) := pose p q (𝟙 _) (Contracts.src p ≫ s)
  (Contracts.tgt p ≫ s) (section_source p q s hs) (section_target p q s hs)

theorem onEnds_refl : refl p ≫ onEnds p q s hs = s ≫ stationary p q := by
  apply frame_ext
  · rw [Category.assoc,onEnds,pose_start,← Category.assoc,refl_src,Category.id_comp,
      Category.assoc,stationary_begin,Category.comp_id]
  · rw [Category.assoc,onEnds,pose_end,← Category.assoc,refl_tgt,Category.id_comp,
      Category.assoc,stationary_end,Category.comp_id]
  · rw [Category.assoc,onEnds,pose_route,Category.id_comp,refl_curve,Category.assoc,
      stationary_route,← Category.assoc,hs,Category.id_comp]

abbrev sectionCurve := curve p ≫ (exp pathWeight).map s

theorem section_boundary :
    sectionCurve p s ≫ (boundary q).π =
      onEnds p q s hs ≫ Route.problemAt p q (along p q) := by
  apply (path_iff p q _ _).mpr
  have k (b : Bool) : (exp pathWeight).map s ≫ evalAt b D =
      evalAt b E ≫ (exp (MonoidalCategoryStruct.tensorUnit SSet)).map s :=
    (pre (constant.map (Identity.vertex b))).naturality s
  unfold onEnds sectionCurve
  rw [pose_start,pose_end,pose_route,Category.id_comp,Category.assoc,k,
    ← Category.assoc,path_ends,Category.assoc (curve p),k,
    ← Category.assoc (curve p),path_ends,Category.assoc (curve p),← Functor.map_comp,hs,
    (exp pathWeight).map_id]
  refine ⟨?_,?_,Category.comp_id _⟩
  all_goals simp only [Category.assoc,Identity.singleton,still_natural,Bool.false_eq_true,
    ↓reduceIte,Contracts.src,Contracts.tgt]

def sectionPath (hs : s ≫ q = 𝟙 E) : Path p ⟶ (Lift p q).left :=
  pullback.lift (sectionCurve p s) (onEnds p q s hs) (section_boundary p q s hs)

theorem section_over : sectionPath p q s hs ≫ (Lift p q).hom = onEnds p q s hs :=
  pullback.lift_snd _ _ _

theorem section_value : sectionPath p q s hs ≫ Route.path p q (along p q) = sectionCurve p s :=
  pullback.lift_fst _ _ _

theorem section_refl :
    refl p ≫ sectionPath p q s hs = s ≫ Route.constantPath (along_based p q) := by
  apply (IsPullback.of_hasPullback (boundary q).π (Route.problemAt p q (along p q))).hom_ext
  · rw [Category.assoc,section_value,sectionCurve,← Category.assoc,refl_curve,
      still_natural,Category.assoc,Route.constantPath_value]
  · change (_ ≫ _) ≫ (Lift p q).hom = (_ ≫ _) ≫ (Lift p q).hom
    rw [Category.assoc,section_over,onEnds_refl,Category.assoc,Route.constantPath_over]

variable (c : Carry p q) (a : Action p q c)
abbrev apd (hs : s ≫ q = 𝟙 E) (a : Action p q c) :=
  sectionPath p q s hs ≫ a.map.left

theorem apd_over :
    apd p q s c hs a ≫ (EqAfter p q c).hom = onEnds p q s hs := by
  rw [apd,Category.assoc,Over.w,section_over]

theorem apd_beta :
    refl p ≫ apd p q s c hs a = s ≫ Route.constantPath (fixed_based p q c) := by
  rw [apd,← Category.assoc,section_refl,Category.assoc,a.beta]

end HomotopyPushout.Transport
end RSTT.Triangulated
