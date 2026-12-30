import FlatParameters.RhoCodeAction

/-! Evaluate the path of pullback points at an arbitrary path to the fixed arrow. -/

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

namespace Square
open Family (arrows)

def M := free 5
def Z := free 6
def scope (Γ : Env) (n : Nat) := ((stage Γ n).bind (arrows 5)).bind (onSource M 6)
def applyTo (v x : Expr) : Expr :=
  match v with
  | .bind .pi _ y => Expr.subst 0 x y
  | _ => v
def twice (t : Expr) := (t.wk 0).wk 0
def action (n : Nat) := Expr.bind .lam (Literal.source 5) (Apply.derive n)
def pointwise (n : Nat) := Expr.bind .pi (Literal.source 5) (Apply.result n)
def atPair (n : Nat) := evaluate (twice (action n)) (fst Z 7) (M 7)
def codomain (n : Nat) := applyTo (applyTo (twice (pointwise n)) (fst Z 7)) (M 7)
def proof (n : Nat) := Expr.two .app (atPair n) (snd Z 7)
def relation (n : Nat) := applyTo (codomain n) (snd Z 7)
def vertex := app label (boundary (fst Z))
def named := eq vertex M
def prescribed := app (lam Literal.source fun h => eq (app Literal.direct h) M) (fst Z)
theorem namedBeta : Conv (prescribed 7) (named 7) :=
  ((conversion _ _ 85).get (by decide +kernel)).down

variable (Γ : Env) (n : Nat)
theorem markTyped : Judges (scope Γ n) (M 7) (arrows 7) := by
  have m : Judges ((stage Γ n).bind (arrows 5)) (M 6) (arrows 6) := .here
  exact m.wk (onSource M 6)
theorem zTyped : Judges (scope Γ n) (Z 7) (onSource M 7) := .here
theorem prescribedTyped (h : Judges (stage Γ n) (horns 5) (.univ n))
    (b : Judges (Δ Γ n) (boundary H 6) (horns 6)) :
    Judges (scope Γ n) (snd Z 7) (named 7) := by

  let m := arrows 5
  let e := onSource M 6
  have q := b.ren (RenOK.under (RenOK.weak (μ:=.plain) (b:=m)))
  have r := q.ren (RenOK.under (RenOK.weak (μ:=.plain) (b:=e)))
  have x : Judges (scope Γ n) (boundary (fst Z) 7) (horns 7) := r.inst (zTyped Γ n).fst
  have v := (((labelTyped Γ n h).wk m).wk e).app x
  exact (zTyped Γ n).snd.conv (Judges.ident (((Family.arrowsTyped Γ n).wk m).wk e)
    v (markTyped Γ n)) namedBeta

theorem proofTyped
    (p : Judges (Δ Γ n) (Apply.derive n) (Apply.result n))
    (q : Judges (scope Γ n) (snd Z 7) (named 7)) :
    Judges (scope Γ n) (proof n) (relation n) := by
  have u : Judges (stage Γ n) (action n) (pointwise n) := .lam (Literal.sourceTyped Γ n) p
  have t := (u.wk (arrows 5)).wk (onSource M 6)
  have v := (t.app (zTyped Γ n).fst).app (markTyped Γ n)
  exact v.app q
theorem proofTyped0 : Judges (scope Γ 0) (proof 0) (relation 0) :=
  proofTyped Γ 0 (Apply.pathTyped0 Γ)
    (prescribedTyped Γ 0 (hornsTyped0 Γ) (Open.boundaryTyped0 Γ))
theorem proofTyped1 : Judges (scope Γ 1) (proof 1) (relation 1) :=
  proofTyped Γ 1 (Apply.pathTyped1 Γ)
    (prescribedTyped Γ 1 (hornsTyped1 Γ) (Open.boundaryTyped1 Γ))
end Square
end Reinsert
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
