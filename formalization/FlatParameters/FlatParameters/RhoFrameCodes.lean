import FlatParameters.RhoActOnCodes

/-! Specialize both common-vertex codes and their equality to the actual order witnesses. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

namespace Seam

open Squares (X A stage)
open Pullback.Standard (frame res)
open Literal (H Δ)

namespace Reinsert
open Pullback.Standard (displayed displayedTotal forget forgetEdge)

open Pullback (Frame)
def transform (d : Frame) (x a h v : Form) :=
  Joint.specialize v d.corner x a (d.center h)
    (app d.low d.b) (app d.refl d.b) d.common (d.baseHorn x) (basePoint d x h)
def domain (d : Frame) (x a h : Form) :=
  Joint.span d.corner x a (d.center h)
    (app d.low d.b) (app d.refl d.b) d.common (basePoint d x h)
def fiber := domain frame X A H
def elt (v : Form) := transform frame X A H v
def allCases (n : Nat) (s t : Form) := inputs n all (Joint.statement n s t)

namespace At
open Pullback.Standard.Variables (d x a checkAfter assignment)
open Transpose (add)
def z := free 10
def u := free 11
def v := free 12
def p := free 13
def checkAt := domain d x a z
def appAt (v : Form) := transform d x a z v
def relation := eq (appAt u) (appAt v)
def point (n : Nat) := (Pullback.Standard.Variables.scope n).bind (primary d x a 10)
def one (n : Nat) := (point n).bind (Joint.family n 11)
def both (n : Nat) := ((one n).bind (Joint.family n 12)).bind (allCases n u v 13)
def args (n : Nat) := FlatParameters.lift (Pullback.Standard.Variables.args n)
theorem cast {Γ : Env} {s t a b : Expr} (p : Judges Γ s a) (l : s = t) (r : a = b) :
    Judges Γ t b := l ▸ r ▸ p
def actual (n : Nat) :=
  add (add (add (args n) (Joint.fromTotal n 6)) (Joint.fromSections n 6)) (Joint.assembled n 6)
theorem initial0 (Γ : Env) : SubOK (point 0).env (Δ Γ 0) (args 0) :=
  SubOK.under (μ:=.plain) (b:=primary d x a 10)
    (assignment Γ 0 (Pullback.turnReady0.closed 0 _))
theorem assign0 (Γ : Env) : SubOK (both 0).env (Δ Γ 0) (actual 0) := by
  unfold both one actual
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    refine cast (Joint.fullTyped0 _) ?_ ?_ <;> decide +kernel)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    refine cast (Joint.fromSectionsTyped0.closed 0 _) ?_ ?_ <;> decide +kernel)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    refine cast (Joint.fromTotalTyped0.closed 0 _) ?_ ?_ <;> decide +kernel)
  exact initial0 Γ
theorem specialize0 (Γ : Env) (s : Form)
    (j : Judges (Δ Γ 0) (s 6) (Joint.family 0 6)) :
    Judges (Δ Γ 0) (elt s 6) (fiber 6) := by
  have ok : SubOK (one 0).env (Δ Γ 0) (add (args 0) (s 6)) := by
    unfold one
    exact @Transpose.extend _ _ _ _ .plain _ (initial0 Γ) j
  exact checkAfter (u:=appAt u 12) (t:=checkAt 12) (one 0) ok (by decide +kernel)
theorem action0 (Γ : Env) :
    Judges (Δ Γ 0) (elt (Joint.assembled 0) 6)
      (eq (elt (Joint.fromTotal 0)) (elt (Joint.fromSections 0)) 6) := by
  have t := checkAfter (u:=appAt p 14) (t:=relation 14) (both 0) (assign0 Γ) (by decide +kernel)
  refine cast t ?_ ?_ <;> decide +kernel

theorem initial1 (Γ : Env) : SubOK (point 1).env (Δ Γ 1) (args 1) :=
  SubOK.under (μ:=.plain) (b:=primary d x a 10)
    (assignment Γ 1 (Pullback.turnReady1.closed 0 _))
theorem assign1 (Γ : Env) : SubOK (both 1).env (Δ Γ 1) (actual 1) := by
  unfold both one actual
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    refine cast (Joint.fullTyped1 _) ?_ ?_ <;> decide +kernel)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    refine cast (Joint.fromSectionsTyped1.closed 0 _) ?_ ?_ <;> decide +kernel)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    refine cast (Joint.fromTotalTyped1.closed 0 _) ?_ ?_ <;> decide +kernel)
  exact initial1 Γ
theorem specialize1 (Γ : Env) (s : Form)
    (j : Judges (Δ Γ 1) (s 6) (Joint.family 1 6)) :
    Judges (Δ Γ 1) (elt s 6) (fiber 6) := by
  have ok : SubOK (one 1).env (Δ Γ 1) (add (args 1) (s 6)) := by
    unfold one
    exact @Transpose.extend _ _ _ _ .plain _ (initial1 Γ) j
  exact checkAfter (u:=appAt u 12) (t:=checkAt 12) (one 1) ok (by decide +kernel)
theorem action1 (Γ : Env) :
    Judges (Δ Γ 1) (elt (Joint.assembled 1) 6)
      (eq (elt (Joint.fromTotal 1)) (elt (Joint.fromSections 1)) 6) := by
  have t := checkAfter (u:=appAt p 14) (t:=relation 14) (both 1) (assign1 Γ) (by decide +kernel)
  refine cast t ?_ ?_ <;> decide +kernel
end At
end Reinsert
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
