import FlatParameters.RhoRegroup

/-! The projection of each outgoing edge and the path code at the common source determine the displayed horn. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Outer

def comparison (n : Nat) (i b x a : Script) :=
  Actual.composite (shared i b (full x a)) (splitBoth n i b x a) (gather i b x a)
def comparisonType (n : Nat) := withPoint n piT fun i b x a =>
  eqv (shared i b (full x a)) (displayedHorn i b x a) (comparison n i b x a)
def compare (n : Nat) := lam (splitType n) fun h => lam (grouped n) fun g =>
  lam (Actual.chain n) fun join =>
  withPoint n lam fun i b x a =>
    Actual.chainAt join (shared i b (full x a)) (arranged i b x a) (displayedHorn i b x a)
      (splitBoth n i b x a) (gather i b x a) (bin (bin h i b) x a) (bin (bin g i b) x a)
def compareArgs (n : Nat) := arr (splitType n) (arr (grouped n)
  (arr (Actual.chain n) (comparisonType n)))
theorem compareChecked0 : Every .empty (compare 0).read (compareArgs 0).read :=
  verified (t := compare 0) (a := compareArgs 0) 90 (by unfold derivable; decide +kernel)
theorem compareChecked1 : Every .empty (compare 1).read (compareArgs 1).read :=
  verified (t := compare 1) (a := compareArgs 1) 90 (by unfold derivable; decide +kernel)
def comparisonProof (n : Nat) :=
  Expr.two .app (evaluate (compare n).read (splitProof n) (regroupProof n)) (Actual.composeEquiv n)
theorem comparisonTyped0 (Γ : Env) : Judges Γ (comparisonProof 0) (comparisonType 0).read :=
  (((compareChecked0.closed 0 Γ).app (splitTyped0 Γ)).app
    (regroupTyped0 Γ)).app (Actual.composeTyped0 Γ)
theorem comparisonTyped1 (Γ : Env) : Judges Γ (comparisonProof 1) (comparisonType 1).read :=
  (((compareChecked1.closed 0 Γ).app (splitTyped1 Γ)).app
    (regroupTyped1 Γ)).app (Actual.composeTyped1 Γ)
end Outer
end RSTT.FlatParameters.Derivation.Promotion.Rho
