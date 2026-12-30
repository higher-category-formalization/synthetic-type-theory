import FlatParameters.PowerDivide

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace PowerSplit
open Script
open SmallPower (apply5 call)

def space (i x a : Script) := lam (arr i x) (row i a)
def separate (i x a : Script) :=
  lam (arr i (full x a)) fun v =>
    pair (full (arr i x) (space i x a)) (lam i fun j => fst (app v j)) (lam i fun j => snd (app v j))
def named (n : Nat) := enter n piT fun i x a =>
  eqv (arr i (full x a)) (full (arr i x) (space i x a)) (separate i x a)
def adjust (n : Nat) := lam (divType n) fun p => asT p (named n)
def adjustType (n : Nat) := arr (divType n) (named n)
theorem adjustChecked0 : Every .empty (adjust 0).read (adjustType 0).read :=
  verified (t:=adjust 0) (a:=adjustType 0) 100 (by unfold derivable; decide +kernel)

theorem adjustChecked1 : Every .empty (adjust 1).read (adjustType 1).read :=
  verified (t:=adjust 1) (a:=adjustType 1) 100 (by unfold derivable; decide +kernel)



def namedOp (n : Nat) := Expr.two .app (adjust n).read (op n)
theorem namedTyped (Γ : Env) (n : Nat) (hn : n ≤ 1) :
    Judges Γ (namedOp n) (named n).read := by
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl | rfl
  · exact (adjustChecked0.closed 0 Γ).app (opTyped Γ _ hn)
  · exact (adjustChecked1.closed 0 Γ).app (opTyped Γ _ hn)

end PowerSplit
end RSTT.FlatParameters.Derivation
