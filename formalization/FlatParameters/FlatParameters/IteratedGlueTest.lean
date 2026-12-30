import FlatParameters.IteratedGlueLines

/-! Formation of the line test and ordinary reindexing of the underlying family map. -/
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

theorem wkMap (hf : Judges Γ f (Map x a b)) (z : Expr) :
    Judges (Γ.bind z) (f.wk 0) (Map (x.wk 0) (a.wk 0) (b.wk 0)) := by
  simpa only [wk_subst,sub_Map,Env.bind] using hf.wk z

theorem pullMap (hy : Judges Γ y (.univ j))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hf : Judges Γ f (Map x a b)) (hv : Judges Γ v (y.fn x)) :
    Judges Γ (after y f v) (Map y (after y a v) (after y b v)) := by
  have z := (hv.wkFn y).applyFn .here
  have t := RelativeGluing.mapping (wkMap hf _) z
  have u := (Display.evalTyped (hy.after ha hv)).fn (Display.evalTyped (hy.after hb hv))
  exact .lam hy (t.conv u (.symm (.bind (MarkedRows.bodyBeta _ _) (convWk (MarkedRows.bodyBeta _ _)))))

theorem rowsTyped (ha : Judges Γ a (I.fn (.univ 0))) : Judges Γ (rows a) (.univ 0) :=
  .pi (.basic .interval) (Display.evalTyped ha)
theorem marksTyped (ha : Judges Γ a (I.fn (.univ 0))) (ht : Judges Γ t (rows a)) :
    Judges Γ (marks a t) (.univ 0) := by
  have h : Judges Γ (P 0) (.bind .pi (I.fn (.univ 0)) ((rows (.var 0)).fn (.univ 0))) := pTyped Γ
  have u := h.app ha
  rw [← sub_replace,sub_fn,sub_rows] at u
  exact u.applyFn ht
theorem appliedTyped (hf : Judges Γ f (Map I a b)) (ht : Judges Γ t (rows a)) :
    Judges Γ (applied f t) (rows b) := by
  have h := (wkMap hf I)
  have v := RelativeGluing.mapping h (.here (Γ:=Γ) (a:=I))
  have u := ht.wk I
  rw [wk_subst (rows _),sub_rows,← wk_subst] at u
  have k := u.app (.here (Γ:=Γ) (a:=I))
  rw [Display.evalBeta] at k
  exact .lam (.basic .interval) (v.applyFn k)

theorem lineTyped (ha : Judges Γ a (I.fn (.univ 0))) (hb : Judges Γ b (I.fn (.univ 0)))
    (hf : Judges Γ f (Map I a b)) : Judges Γ (preservesLine a b f) (.univ 0) := by
  have z := Judges.here (Γ:=Γ) (a:=rows a)
  rw [wk_subst,sub_rows,← wk_subst] at z
  exact .pi (rowsTyped ha) ((marksTyped (ha.wkFn _) z).fn
    (marksTyped (hb.wkFn _) (appliedTyped (wkMap hf _) z)))

theorem testTyped (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hf : Judges Γ f (Map x a b)) (hv : Judges Γ v (I.fn x)) :
    Judges Γ (test a b f v) (.univ 0) := by
  have hi : Judges Γ I (.univ 0) := .basic .interval
  exact lineTyped (hi.after ha hv) (hi.after hb hv) (pullMap hi ha hb hf hv)

theorem preservesTyped (hx : Judges Γ x (.univ i)) (ha : Judges Γ a (x.fn (.univ 0)))
    (hb : Judges Γ b (x.fn (.univ 0))) (hf : Judges Γ f (Map x a b)) :
    Judges Γ (Preserves x a b f) (.univ i) := by
  have h := Judges.here (Γ:=Γ) (a:=I.fn x)
  rw [wk_fn] at h
  have w := Judges.pi (Judges.fn (.basic .interval) hx)
    (testTyped (ha.wkFn _) (hb.wkFn _) (wkMap hf _) h)
  simp only [Nat.max_zero,Nat.zero_max] at w
  rw [expand]
  exact w
end RSTT.FlatParameters.Derivation.IteratedGlue
