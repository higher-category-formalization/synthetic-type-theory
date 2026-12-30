import FlatParameters.RhoArrow

/-! The projection is an honest Σ projection and the pullback uses
its full fiber. Reduction identifies both outgoing base faces and
the map on the first total edge. -/

open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT.Form TT.Induction Disjunction Horn Promotion Promotion.Geometry
open Promotion.Rho Promotion.Rho.Pullback Promotion.Rho.Pullback.Standard
set_option maxRecDepth 31000
set_option maxHeartbeats 6800000

namespace PullbackExamples

def object := Form.sum Standard.base (app Standard.displayed)
def projection := lam object fst
def boundary := Form.sum Family.triangles fun f =>
  Form.sum object fun w => eq (app projection w) (app Standard.res f)
example (Γ : Env) : Judges (Squares.stage Γ 0) (boundary 5) (.univ 0) := space0 Γ
example (Γ : Env) : Judges (Squares.stage Γ 1) (boundary 5) (.univ 1) := space1 Γ
example (Γ : Env) :
    Judges (Squares.stage Γ 1) (Standard.proof 1)
      (isEquiv Family.boundary boundary (toPullback 1) 5) := comparison1 Γ

example : Conv (fst (app Standard.res (free 5)) 6) (compose I (free 5) TT.edge01 6) :=
  ((conversion _ _ 75).get (by decide +kernel)).down
example : Conv (fst (snd (app Standard.res (free 5))) 6) (compose I (free 5) TT.diagonal 6) :=
  ((conversion _ _ 75).get (by decide +kernel)).down
example (n : Nat) :
    Conv (app Standard.bottom (app (toPullback n) (free 5)) 6)
      (app Family.edge (free 5) 6) := Standard.first n

def fixed (n : Nat) (k : Form) := all Family.arrows fun e =>
  arr (app Family.isLocal e)
    (isEquiv (Literal.fixedAt (arr TT.simplex Family.whole) Literal.direct e)
      (Literal.fixedAt boundary Standard.bottom e) (Standard.rho n k e))
def statement (n : Nat) := hypotheses n (Expr.subst 0 (Literal.witness n) (fixed n (free 5) 6))
example (Γ : Env) : Judges Γ (Standard.derivation 0) (statement 0) := Standard.restrict0 Γ
example (Γ : Env) : Judges Γ (Standard.derivation 1) (statement 1) := Standard.restrict1 Γ

end PullbackExamples
