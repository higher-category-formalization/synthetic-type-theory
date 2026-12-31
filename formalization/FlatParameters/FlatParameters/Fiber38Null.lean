import FlatParameters.Fiber38Actual
import FlatParameters.HomLocality
import FlatParameters.Diagram38Separate

/-! An embedding on the hom type reflects equality at the ends
of a line. Transfer this comparison from the presentation with two
endpoint paths back to the original homotopy fiber. -/
namespace RSTT.FlatParameters.Derivation.Fiber38
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 2000

open HomEndpoints (separateTyped comparisonTyped)
open HomLocality (ends ofEnds)
open Diagram38.Projection (Hom homTyped jointCat)
variable {Γ : Env} {a b e q z : Expr}

theorem cancel {x y f h u v p : Expr} (hx : Judges Γ x (.univ 1)) (hy : Judges Γ y (.univ 0))
    (hf : Judges Γ f (x.fn y)) (hh : Judges Γ h (Detection.embedding x y f))
    (hu : Judges Γ u x) (hv : Judges Γ v x)
    (hp : Judges Γ p (.two .ident (.two .app f u) (.two .app f v))) :
    ∃ k, Judges Γ k (.two .ident u v) := by
  have t := hf.applyFn hv
  have m := pairFiber hx hy hf t hu hp
  have n := pairFiber hx hy hf t hv (.refl t)
  have d := Test.applyProp (Detection.unique hh t) m n
  let w := fiber x f (.two .app f v)
  have j : Judges Γ (.bind .lam w (.one .fst (.var 0))) (w.fn x) :=
    .lam (fiberTyped hx hy hf t) (Judges.here (a:=w)).fst
  exact ⟨_,(j.ap m n d).conv (.ident hx hu hv)
    (.two (.trans .beta .fst) (.trans .beta .fst))⟩

def agrees (a b q : Expr) :=
  Expr.two .ident (.two .app (imageAt a b) (.two .app q (.basic .lo)))
    (.two .app (imageAt a b) (.two .app q (.basic .hi)))
def ImageCondition :=
  ∀ {Δ : Env} {a b q : Expr}, Judges Δ a TT.cat → Judges Δ b TT.cat →
    Judges Δ q (fixed a b).power → ∃ k, Judges Δ k (agrees a b q)

theorem fixedTyped (ha : Judges Γ a TT.cat) (hb : Judges Γ b TT.cat) :
    Judges Γ (fixed a b) (.univ 1) := separateTyped (Categories.categoryTyped Γ) ha hb

theorem wk_fixed (a b : Expr) : (fixed a b).wk 0 = fixed (a.wk 0) (b.wk 0) := by
  rw [fixed,wk_subst,HomEndpoints.sub_separate,constSub _ (Categories.categoryTyped .empty),
    ← wk_subst,← wk_subst]; rfl

theorem wk_image (a b : Expr) : (imageAt a b).wk 0 = imageAt (a.wk 0) (b.wk 0) := by
  rw [imageAt,wk_subst,Apply.sub_eval,constSub _ (Categories.categoryTyped .empty),
    constSub _ (Categories.objectsTyped .empty),constSub _ (actionTyped .empty),
    ← wk_subst,← wk_subst]; rfl

theorem lineVar (Γ : Env) (a b : Expr) :
    Judges (Γ.bind (fixed a b).power) (.var 0) (fixed (a.wk 0) (b.wk 0)).power := by
  rw [← wk_fixed,← wk_power]; exact .here

theorem ofImage (he : Judges Γ e premise)
    (ha : Judges Γ a TT.cat) (hb : Judges Γ b TT.cat) (hz : Judges (Γ.bind (fixed a b).power) z
      (agrees (a.wk 0) (b.wk 0) (.var 0))) :
    ∃ k, Judges Γ k (Directed38.stability a b) := by
  obtain ⟨_,k⟩ := embedding he ha hb
  let w := (fixed a b).power
  have hf := (imageTyped ha hb).wkFn w
  have h := Detection.wkEmbedding k w
  rw [wk_image,wk_fixed] at hf
  rw [wk_image,wk_fixed] at h
  have u := lineVar Γ a b
  have x := (fixedTyped ha hb).wk w
  rw [wk_fixed] at x
  obtain ⟨_,r⟩ := cancel x ((SingletonMap.functorsTyped ha hb).wk w) hf h
    (u.applyFn (.basic .lo)) (u.applyFn (.basic .hi)) hz
  have p := Judges.lam (HomEndpoints.powerTyped (fixedTyped ha hb)) r
  have t := Categories.categoryTyped Γ
  have v := HomLocality.Transfer.typed (.inr rfl) (HomEndpoints.jointTyped t ha hb)
    (fixedTyped ha hb) (comparisonTyped t ha hb) p
  have s := ofEnds (.inr rfl) (HomEndpoints.jointTyped t ha hb) v
  rw [jointCat] at s
  exact ⟨_,s⟩
theorem ofImages (he : Judges Γ e premise)
    (ha : Judges Γ a TT.cat) (hb : Judges Γ b TT.cat) (h : ImageCondition) :
    ∃ k, Judges Γ k (Directed38.stability a b) := by
  have u := ha.wk (fixed a b).power
  have v := hb.wk (fixed a b).power
  rw [Expr.closed_wk _ 0 (Categories.categoryTyped .empty).scope] at u v
  obtain ⟨_,z⟩ := h u v (lineVar Γ a b)
  exact ofImage he ha hb z

end RSTT.FlatParameters.Derivation.Fiber38
