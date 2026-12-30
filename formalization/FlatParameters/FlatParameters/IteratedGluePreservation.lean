import FlatParameters.IteratedGlueComposite

/-! Compose preservation witnesses by feeding the first marked section to the second map. -/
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

def combine (a f u v : Expr) :=
  Expr.bind .lam (rows a) (after (marks (a.wk 0) (.var 0))
    (.two .app (v.wk 0) (applied (f.wk 0) (.var 0))) (Display.eval u))
def composition (x a f u v : Expr) :=
  Expr.bind .lam (I.fn x) (combine (after I (a.wk 0) (.var 0)) (after I (f.wk 0) (.var 0))
    (Display.eval u) (Display.eval v))

theorem sub_combine (s : Sub) (a f u v : Expr) :
    sub s (combine a f u v) = combine (sub s a) (sub s f) (sub s u) (sub s v) := by
  simp only [combine,sub,sub_after,sub_rows,sub_marks,sub_applied,Display.eval,sub_wk]; rfl
theorem sub_composition (s : Sub) (x a f u v : Expr) :
    sub s (composition x a f u v) =
      composition (sub s x) (sub s a) (sub s f) (sub s u) (sub s v) := by
  simp only [composition,sub,sub_fn,sub_after,sub_combine,Display.eval,sub_wk,I]; rfl

theorem wkLine (hu : Judges Γ u (preservesLine a b f)) (z : Expr) :
    Judges (Γ.bind z) (u.wk 0) (preservesLine (a.wk 0) (b.wk 0) (f.wk 0)) := by
  simpa only [wk_subst,sub_preservesLine,Env.bind] using hu.wk z
theorem combineTyped (ha : Judges Γ a (I.fn (.univ 0))) (hc : Judges Γ c (I.fn (.univ 0)))
    (hf : Judges Γ f (Map I a b)) (hg : Judges Γ g (Map I b c))
    (hu : Judges Γ u (preservesLine a b f)) (hv : Judges Γ v (preservesLine b c g)) :
    Judges Γ (combine a f u v) (preservesLine a c (comp I a g f)) := by
  have hi : Judges Γ I (.univ 0) := .basic .interval
  have z := Judges.here (Γ:=Γ) (a:=rows a)
  rw [wk_subst,sub_rows,← wk_subst] at z
  have k := marksTyped (ha.wkFn _) z
  have d := k.after (onSection (wkLine hv _) (appliedTyped (wkMap hf _) z))
    (onSection (wkLine hu _) z)
  have s := marksTyped (hc.wkFn _) (appliedTyped (wkMap (compTyped hi ha hf hg) _) z)
  refine .lam (rowsTyped ha) (d.conv (k.fn s) ?_)
  rw [wk_comp]
  exact .bind (.refl _) (convWk (.two (.refl _) (compSection _ _ _ _).symm))

theorem compose (hx : Judges Γ x (.univ i)) (ha : Judges Γ a (x.fn (.univ 0)))
    (hb : Judges Γ b (x.fn (.univ 0))) (hc : Judges Γ c (x.fn (.univ 0)))
    (hf : Judges Γ f (Map x a b)) (hg : Judges Γ g (Map x b c))
    (hu : Judges Γ u (Preserves x a b f)) (hv : Judges Γ v (Preserves x b c g)) :
    Judges Γ (composition x a f u v) (Preserves x a c (comp x a g f)) := by
  have z := Judges.here (Γ:=Γ) (a:=I.fn x)
  rw [wk_fn] at z
  have hi : Judges (Γ.bind (I.fn x)) I (.univ 0) := .basic .interval
  have d := combineTyped (hi.after (ha.wkFn _) z) (hi.after (hc.wkFn _) z)
    (pullMap hi (ha.wkFn _) (hb.wkFn _) (wkMap hf _) z)
    (pullMap hi (hb.wkFn _) (hc.wkFn _) (wkMap hg _) z)
    (atLine (wkPreserves hu _) z) (atLine (wkPreserves hv _) z)
  have s := testTyped (ha.wkFn _) (hc.wkFn _) (wkMap (compTyped hx ha hf hg) _) z
  rw [expand]
  refine .lam (Judges.fn (.basic .interval) hx) (d.conv s ?_)
  rw [wk_comp]
  exact lineCongr (.refl _) (.refl _) (compLine _ _ _ _ _).symm
end RSTT.FlatParameters.Derivation.IteratedGlue
