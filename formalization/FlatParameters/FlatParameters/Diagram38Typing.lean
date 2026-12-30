import FlatParameters.Diagram38Beta

/-! The record has two small endpoint types and a map between them. -/
namespace RSTT.FlatParameters.Derivation.Diagram38
open TT
open RelativeGluing (Product Map Glue sub_Map sub_Product sub_Glue productTyped)
open GlueLift (Preserves)
open Glue36
open Glue36.Applied (args)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

variable {Γ : Env} {x a b f r : Expr} {n : Nat}

theorem tailTyped (ha : Judges Γ a (.univ 0)) :
    Judges Γ (tail a) (.univ 1) :=
  .sigma (.typeU 0) ((ha.wk _).fn .here)

theorem arrowTypeTyped (Γ : Env) : Judges Γ arrowType (.univ 1) :=
  .sigma (.typeU 0) (tailTyped .here)

theorem recordTyped (ha : Judges Γ a (.univ 0)) (hb : Judges Γ b (.univ 0))
    (hf : Judges Γ f (a.fn b)) : Judges Γ (record a b f) arrowType := by
  refine .pack (arrowTypeTyped Γ) ha ?_
  rw [← sub_replace,sub_tail]
  refine .pack (tailTyped ha) hb ?_
  rw [← sub_replace,sub_fn,sub_replace,Expr.sub_wk]
  exact hf

theorem RTyped (hx : Judges Γ x (.univ n)) (ha : Judges Γ a (x.fn (.univ 0)))
    (hb : Judges Γ b (x.fn (.univ 0))) (hf : Judges Γ f (Map x a b)) :
    Judges Γ (R x a b f) (x.fn arrowType) := by
  have u : Judges (Γ.bind x) (f.wk 0) (Map (x.wk 0) (a.wk 0) (b.wk 0)) := by
    simpa only [wk_subst,sub_Map,Env.bind] using hf.wk x
  exact .lam hx (recordTyped (Display.evalTyped ha) (Display.evalTyped hb)
    (RelativeGluing.mapping u .here))

theorem readTail (hr : Judges Γ r arrowType) :
    Judges Γ (.one .snd r) (tail (.one .fst r)) := by
  have t := hr.snd
  rw [← sub_replace,sub_tail] at t
  exact t
theorem readArrow (hr : Judges Γ r arrowType) :
    Judges Γ (.one .snd (.one .snd r))
      ((Expr.one .fst r).fn (.one .fst (.one .snd r))) := by
  have t := (readTail hr).snd
  rw [← sub_replace,sub_fn,sub_replace,Expr.sub_wk] at t
  exact t

theorem sourceTyped (hx : Judges Γ x (.univ n)) (hr : Judges Γ r (x.fn arrowType)) :
    Judges Γ (source x r) (x.fn (.univ 0)) :=
  .lam hx ((hr.wkFn x).applyFn .here).fst
theorem destTyped (hx : Judges Γ x (.univ n)) (hr : Judges Γ r (x.fn arrowType)) :
    Judges Γ (dest x r) (x.fn (.univ 0)) :=
  .lam hx (readTail ((hr.wkFn x).applyFn .here)).fst
theorem arrowTyped (hx : Judges Γ x (.univ n)) (hr : Judges Γ r (x.fn arrowType)) :
    Judges Γ (arrow x r) (Map x (source x r) (dest x r)) := by
  have t : Judges (Γ.bind x) (Display.eval r) arrowType := (hr.wkFn x).applyFn .here
  have u := (Display.evalTyped (sourceTyped hx hr)).fn (Display.evalTyped (destTyped hx hr))
  exact .lam hx ((readArrow t).conv u (.symm
    (.bind (MarkedRows.bodyBeta _ _) (convWk (MarkedRows.bodyBeta _ _)))))

theorem decodeTyped {w : Expr} (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a ((Product x).fn (.univ 0)))
    (hw : Judges Γ w (Categories.coherent (Product x) a)) :
    Judges Γ (decode x a w) (x.fn arrowType) := by
  have h : SubOK (Open.context .empty 1) Γ (args x a w) := Applied.assigned hx ha hw
  exact RTyped hx (Applied.atAxisTyped h false) (Applied.atAxisTyped h true) (Applied.alphaTyped h)
end RSTT.FlatParameters.Derivation.Diagram38
