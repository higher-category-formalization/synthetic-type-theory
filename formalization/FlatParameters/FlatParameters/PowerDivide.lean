import FlatParameters.PowerSplitLaws

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace PowerSplit
open Script
open SmallPower (apply5 call)

def divType (n : Nat) := enter n piT fun i x a =>
  eqv (arr i (full x a)) (packed i x a) (unpack i x a)
def divArgs (n : Nat) := arr (qinvType n) (arr (leftType n) (arr (rightType n) (divType n)))
def divide (n : Nat) := lam (qinvType n) fun q => lam (leftType n) fun l =>
  lam (rightType n) fun r => enter n lam fun i x a =>
    app (apply5 q (arr i (full x a)) (packed i x a) (unpack i x a) (combine i x a)
      (app (call l i x) a)) (app (call r i x) a)
theorem divideChecked0 : Every .empty (divide 0).read (divArgs 0).read :=
  verified (t:=divide 0) (a:=divArgs 0) 100 (by unfold derivable; decide +kernel)

theorem divideChecked1 : Every .empty (divide 1).read (divArgs 1).read :=
  verified (t:=divide 1) (a:=divArgs 1) 100 (by unfold derivable; decide +kernel)



def op (n : Nat) :=
  let l := Expr.two .app (left n).read
    (if n = 0 then shift 0 extProof.read else GlobalChoice.enlarge)
  let r := Expr.two .app (right n).read (etaProof n).read
  evaluate (.two .app (divide n).read (qinvRule n).read) l r
theorem opTyped (Γ : Env) (n : Nat) (hn : n ≤ 1) : Judges Γ (op n) (divType n).read := by
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl | rfl
  · have l := (leftChecked0.closed 0 Γ).app (functionExtensionality Γ 0)
    have r := (rightChecked0.app etaProofChecked0).closed 0 Γ
    exact (((divideChecked0.closed 0 Γ).app (qinv Γ 0)).app l).app r
  · have l := (leftChecked1.closed 0 Γ).app (GlobalChoice.enlargeTyped Γ)
    have r := (rightChecked1.app etaProofChecked1).closed 0 Γ
    exact (((divideChecked1.closed 0 Γ).app (qinv Γ 1)).app l).app r
end PowerSplit
end RSTT.FlatParameters.Derivation
