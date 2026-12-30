import FlatParameters.SingletonEvaluationMaps

/-! Path induction for the action of a dependent family map and reflexivity of the based contraction. -/
namespace RSTT.FlatParameters.Derivation.SingletonMap
open TT
open Diagram38.Interval (X center walk xTyped centerTyped walkAt)
open RelativeGluing (Map sub_Map mapping)
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
set_option pp.maxSteps 1500

variable {Γ : Env} {a b h g z p : Expr}
theorem centerRefl : Conv (.two .app walk center) (.one .refl center) :=
  ((conversion _ _ 55).get (by decide +kernel)).down

def square (a b h z p : Expr) :=
  Expr.two .ident (move a b (.two .app h center) z p) (.two .app h z)
def motiveAt (a b h : Expr) :=
  Expr.bind .lam (identAt center) (square (a.wk 0) (b.wk 0) (h.wk 0) (.var 1) (.var 0))
def motiveOn (a b h : Expr) :=
  Expr.bind .lam X (motiveAt (a.wk 0) (b.wk 0) (h.wk 0))
def sectionPath (a b h z p : Expr) :=
  evaluate (evaluate (.two (.ind 0) X center) (motiveOn a b h)
    (.one .refl (.two .app h center))) z p

theorem sub_square (s : Sub) (a b h z p : Expr) :
    sub s (square a b h z p) =
      square (sub s a) (sub s b) (sub s h) (sub s z) (sub s p) := by
  simp only [square,sub,sub_move]
  rfl

theorem motiveBeta (a b h z p : Expr) :
    Conv (evaluate (motiveOn a b h) z p) (square a b h z p) := by
  refine .trans (.two .beta (.refl _)) ?_
  rw [motiveAt,← sub_replace,sub,sub_square,sub_wk,sub_wk,sub_wk,sub_replace (a.wk 0),Expr.sub_wk,
    sub_replace (b.wk 0),Expr.sub_wk,sub_replace (h.wk 0),Expr.sub_wk]
  refine .trans .beta ?_
  change Conv (Expr.subst 0 p (square (a.wk 0) (b.wk 0) (h.wk 0) (z.wk 0) (.var 0))) _
  rw [← sub_replace,sub_square,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk,
    sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk]
  exact .refl _

theorem wkMap (a b : Expr) : (Map X a b).wk 0 = Map X (a.wk 0) (b.wk 0) := by
  simp only [wk_subst,sub_Map]
  rfl
theorem weaken (hh : Judges Γ h (Map X a b)) (t : Expr) :
    Judges (Γ.bind t) (h.wk 0) (Map X (a.wk 0) (b.wk 0)) := by
  rw [← wkMap]
  exact hh.wk _

variable (ha : Judges Γ a (X.fn (.univ 0))) (hb : Judges Γ b (X.fn (.univ 0)))
    (hh : Judges Γ h (Map X a b))
include ha hb hh

theorem squareTyped (hz : Judges Γ z X) (hp : Judges Γ p (.two .ident center z)) :
    Judges Γ (square a b h z p) (.univ 0) :=
  .ident (cellTyped ha hb hz) (moveTyped ha hb (mapping hh (centerTyped Γ)) hz hp)
    (mapping hh hz)

theorem motiveTyped : Judges Γ (motiveOn a b h) (motive 0 X center) := by
  have t : Judges (Γ.bind X) (.var 0) X := .here
  exact .lam (xTyped Γ) (.lam (.ident (xTyped _) (centerTyped _) t)
    (squareTyped ((ha.wkFn _).wkFn _) ((hb.wkFn _).wkFn _) (weaken (weaken hh _) _)
      (t.wk _) .here))

theorem sectionPathTyped (hz : Judges Γ z X) (hp : Judges Γ p (.two .ident center z)) :
    Judges Γ (sectionPath a b h z p) (square a b h z p) := by
  have e := centerTyped Γ
  have k := motiveTyped ha hb hh
  have d := (Judges.refl (mapping hh e)).conv (k.evaluateMotive e (.refl e))
    (.symm (.trans (motiveBeta _ _ _ _ _) (.two .ind (.refl _))))
  exact ((xTyped Γ).j e k d hz hp).conv (squareTyped ha hb hh hz hp)
    (motiveBeta _ _ _ _ _)

end RSTT.FlatParameters.Derivation.SingletonMap
