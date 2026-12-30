import FlatParameters.RhoOuterPullback

/-! The homotopy pullback of the projection on ordinary horns,
with arbitrary paths over the base and over a total arrow. -/
open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT.Form TT.Induction Disjunction Horn Promotion Promotion.Geometry
open Promotion.Rho Promotion.Rho.Pullback Promotion.Rho.Outer Promotion.Rho.Outer.Ordinary
open Squares (X A stage)
set_option maxRecDepth 31000
set_option maxHeartbeats 7200000

namespace OrdinaryExamples

def actual := Form.sum Family.arrows fun u => Form.sum Family.arrows fun v => eq (app u lo) (app v lo)
def testSpace := Form.sum Family.triangles fun f =>
  Form.sum actual fun z => eq (app toBase z) (app Standard.res f)
def edge := lam testSpace fun z => app label (fst (snd z))

example (Γ : Env) : Judges (stage Γ 0) (decomposeEquiv 0)
    (isEquiv actual Standard.displayedTotal (decomp 0) 5) := decomposeEquiv0 Γ
example (Γ : Env) : Judges (stage Γ 1) (decomposeEquiv 1)
    (isEquiv actual Standard.displayedTotal (decomp 1) 5) := decomposeEquiv1 Γ

def typeAt (n : Nat) (k h : Form) := all Family.arrows fun m =>
  isEquiv (Literal.fixedAt testSpace edge m) (Standard.marked m) (onFixed n k h m)

example : Conv (app edge (free 5) 6) (fst (fst (snd (free 5))) 6) :=
  ((conversion _ _ 90).get (by decide +kernel)).down

def law (n : Nat) := Expr.subst 0 (pathTerm n)
  (Expr.subst 1 ((Ordinary.over n).wk 0) (typeAt n (free 5) (free 6) 7))
example (Γ : Env) : Judges (stage Γ 0) (fixedTerm 0) (law 0) := by
  refine Literal.castType (fixedTyped0 Γ) ?_
  decide +kernel
example (Γ : Env) : Judges (stage Γ 1) (fixedTerm 1) (law 1) := by
  refine Literal.castType (fixedTyped1 Γ) ?_
  decide +kernel

end OrdinaryExamples
