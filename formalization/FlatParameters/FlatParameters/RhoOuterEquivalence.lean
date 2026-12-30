import FlatParameters.RhoOrdinaryProjection

/-! The concrete restriction to the interval compares the two outer horns by the prescribed projection map. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

open Squares (X A stage)
open Pullback.Standard (displayedTotal forget res forgetEdge target)
open Pullback.Standard.Variables (checkAfter)

def applied (h : Expr) := evaluate (evaluate h (I 0) (lo 0)) (X 5) (A 5)
def decomposeEquiv (n : Nat) := applied (comparisonProof n)

def cut (t : Expr) :=
  let atArg := fun v w => Expr.subst 0 w (match v with | Expr.bind _ _ r => r | _ => v)
  atArg (atArg (atArg (atArg t (I 0)) (lo 0)) (X 5)) (A 5)
def caseLaw (n : Nat) := isEquiv horns displayedTotal (decomp n)

theorem beta0 : Conv (cut (comparisonType 0).read) (caseLaw 0 5) :=
  ((conversion _ _ 90).get (by decide +kernel)).down

theorem decomposeEquiv0 (Γ : Env) : Judges (stage Γ 0) (decomposeEquiv 0) (caseLaw 0 5) := by
  have t := ((comparisonTyped0 (stage Γ 0)).app (.basic .interval)).app (.basic .lo)
  have j := (t.app (Family.xTyped Γ 0)).app (Family.aTyped Γ 0)
  have d := Display.totalTyped (Pullback.Standard.Variables.baseTyped0 Γ)
    (Pullback.Standard.Variables.displayTyped0 Γ)
  exact j.conv (invertibleTyped (hornsTyped0 Γ) d (decomposeTyped0 Γ)) beta0

theorem beta1 : Conv (cut (comparisonType 1).read) (caseLaw 1 5) :=
  ((conversion _ _ 90).get (by decide +kernel)).down

theorem decomposeEquiv1 (Γ : Env) : Judges (stage Γ 1) (decomposeEquiv 1) (caseLaw 1 5) := by
  have t := ((comparisonTyped1 (stage Γ 1)).app (.basic .interval)).app (.basic .lo)
  have j := (t.app (Family.xTyped Γ 1)).app (Family.aTyped Γ 1)
  have d := Display.totalTyped (Pullback.Standard.Variables.baseTyped1 Γ)
    (Pullback.Standard.Variables.displayTyped1 Γ)
  exact j.conv (invertibleTyped (hornsTyped1 Γ) d (decomposeTyped1 Γ)) beta1

end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
