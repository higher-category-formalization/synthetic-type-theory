import FlatParameters.IteratedGlueTest

/-! Pull back preservation along an arbitrary map, allowing a different level for the new base. -/
namespace RSTT.FlatParameters.Derivation.IteratedGlue
open TT
open LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open RelativeGluing (Map sub_Map Product sub_Product productTyped Glue glueTyped sub_Glue)
open GlueLift (Preserves)
open Glue36.Applied (subPreserves)
open Promotion.DiagramTest (P pTyped)
variable {Γ : Env} {x y a b c f g h u v w t k z : Expr} {i j : Nat}

theorem lineCongr {a' b' f' : Expr} (ha : Conv a a') (hb : Conv b b') (hf : Conv f f') :
    Conv (preservesLine a b f) (preservesLine a' b' f') := by
  let r := fun u v w => Glue36.Applied.args u v w
  have h := convSub (s:=r a b f) (t:=r a' b' f')
    (by intro n; match n with
        | 0 => exact hf
        | 1 => exact hb
        | 2 => exact ha
        | _+3 => exact .refl _)
    (preservesLine (.var 2) (.var 1) (.var 0))
  rw [sub_preservesLine,sub_preservesLine] at h
  exact h
theorem preservesCongr {a' b' f' : Expr} (x : Expr)
    (ha : Conv a a') (hb : Conv b b') (hf : Conv f f') :
    Conv (Preserves x a b f) (Preserves x a' b' f') := by
  rw [expand,expand]
  exact .bind (.refl _) (lineCongr (afterCongr _ (convWk ha) (.refl _))
    (afterCongr _ (convWk hb) (.refl _)) (afterCongr _ (convWk hf) (.refl _)))

theorem wkPreserves (hu : Judges Γ u (Preserves x a b f)) (z : Expr) :
    Judges (Γ.bind z) (u.wk 0) (Preserves (x.wk 0) (a.wk 0) (b.wk 0) (f.wk 0)) := by
  simpa only [wk_subst,subPreserves,Env.bind] using hu.wk z

def pull (y v u : Expr) :=
  Expr.bind .lam (I.fn y) (.two .app (u.wk 0) (after I (v.wk 0) (.var 0)))
theorem sub_pull (s : Sub) (y v u : Expr) :
    sub s (pull y v u) = pull (sub s y) (sub s v) (sub s u) := by
  simp only [pull,sub,sub_fn,sub_after,sub_wk,I]; rfl

theorem reindex (hy : Judges Γ y (.univ j)) (ha : Judges Γ a (x.fn (.univ 0)))
    (hb : Judges Γ b (x.fn (.univ 0))) (hf : Judges Γ f (Map x a b))
    (hv : Judges Γ v (y.fn x)) (hu : Judges Γ u (Preserves x a b f)) :
    Judges Γ (pull y v u) (Preserves y (after y a v) (after y b v) (after y f v)) := by
  have z := Judges.here (Γ:=Γ) (a:=I.fn y)
  rw [wk_fn] at z
  have hi : Judges (Γ.bind (I.fn y)) I (.univ 0) := .basic .interval
  have k := atLine (wkPreserves hu _) (hi.after (hv.wkFn _) z)
  have r := testTyped ((hy.after ha hv).wkFn _) ((hy.after hb hv).wkFn _)
    (wkMap (pullMap hy ha hb hf hv) _) z
  rw [expand]
  apply Judges.lam (Judges.fn (.basic .interval) hy)
  apply Judges.conv k r
  rw [wk_after,wk_after,wk_after]
  exact .symm (lineCongr (afterAssoc _ _ _ _ _) (afterAssoc _ _ _ _ _) (afterAssoc _ _ _ _ _))

def overFirst (x u : Expr) := pull (Product x) (MarkedRows.baseProjection x) u

theorem firstMap (hx : Judges Γ x (.univ i)) (ha : Judges Γ a (x.fn (.univ 0)))
    (hb : Judges Γ b (x.fn (.univ 0))) (hf : Judges Γ f (Map x a b)) :
    Judges Γ (MarkedRows.pulled x f)
      (Map (Product x) (MarkedRows.pulled x a) (MarkedRows.pulled x b)) := by
  have t := RelativeGluing.mapping (wkMap hf _) (MarkedRows.fstPoint Γ x).fst
  have z := (Display.evalTyped (MarkedRows.pulledTyped hx ha)).fn
    (Display.evalTyped (MarkedRows.pulledTyped hx hb))
  exact .lam (productTyped hx) (t.conv z (.symm (.bind (MarkedRows.bodyBeta _ _)
    (convWk (MarkedRows.bodyBeta _ _)))))

theorem pullFirst (hx : Judges Γ x (.univ i)) (ha : Judges Γ a (x.fn (.univ 0)))
    (hb : Judges Γ b (x.fn (.univ 0))) (hf : Judges Γ f (Map x a b))
    (hu : Judges Γ u (Preserves x a b f)) :
    Judges Γ (overFirst x u)
      (Preserves (Product x) (MarkedRows.pulled x a) (MarkedRows.pulled x b) (MarkedRows.pulled x f)) := by
  have z : Judges Γ (MarkedRows.baseProjection x) ((Product x).fn x) :=
    .lam (productTyped hx) (MarkedRows.fstPoint Γ x).fst
  have t := reindex (productTyped hx) ha hb hf z hu
  have c (w : Expr) : Conv (after (Product x) w (MarkedRows.baseProjection x)) (MarkedRows.pulled x w) :=
    .bind (.refl _) (.two (.refl _) .beta)
  exact t.conv (preservesTyped (productTyped hx) (MarkedRows.pulledTyped hx ha)
    (MarkedRows.pulledTyped hx hb) (firstMap hx ha hb hf)) (preservesCongr _ (c _) (c _) (c _))
end RSTT.FlatParameters.Derivation.IteratedGlue
