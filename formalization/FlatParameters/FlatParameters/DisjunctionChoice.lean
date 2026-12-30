import FlatParameters.OtherElimination
import FlatParameters.PropItself

/-! Use truncation only when the target is known to be a proposition
on each input. First use the propositionality of isProp(T) to obtain
that very witness by truncation induction. -/
namespace RSTT.FlatParameters.Derivation.Disjunction
open TT TT.Form TT.Induction
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def plus := binary .sum
def squash := unary .trunc
def either (p q : Form) := squash (plus p q)
def const (a b : Form) := lam a fun _ => b
def two (f a b : Form) := app (app f a) b
def three (f a b c : Form) := app (two f a b) c
def four (f a b c d : Form) := app (three f a b c) d
def five (f a b c d e : Form) := app (four f a b c d) e
def six (f a b c d e z : Form) := app (five f a b c d e) z

def selfType (i : Nat) := all (U i) fun t => mere (mere t)
def result (i : Nat) := all (U i) fun p => all (U i) fun q => all (U i) fun t =>
  arr (arr p t) (arr (arr q t) (arr (arr p (mere t)) (arr (arr q (mere t))
    (arr (either p q) t))))

def sumMap (i : Nat) (s a p q t u v : Form) :=
  let d := const (plus p q) t
  fst (five s a p q d (pair (Other.sumData i a p q d) u v))

def truncMap (z b w t h k : Form) :=
  fst (five z b w (const (squash w) t) h k)

def sumRule (i : Nat) := all (U i) fun p => all (U i) fun q => all (U i) fun t =>
  arr (arr p t) (arr (arr q t) (arr (plus p q) t))
def truncRule (i : Nat) := all (U i) fun w => all (U i) fun t =>
  arr (arr (squash w) (mere t)) (arr (arr w t) (arr (squash w) t))

def sumCase (i : Nat) :=
  lam (Other.sumType i) fun s => lam (coproduct i) fun a =>
  lam (U i) fun p => lam (U i) fun q => lam (U i) fun t =>
  lam (arr p t) fun u => lam (arr q t) fun v => sumMap i s a p q t u v

def truncCase (i : Nat) :=
  lam (Other.truncType i) fun z => lam (truncation i) fun b =>
  lam (U i) fun w => lam (U i) fun t =>
  lam (arr (squash w) (mere t)) fun h => lam (arr w t) fun k => truncMap z b w t h k

def sumCaseType (i : Nat) := arr (Other.sumType i) (arr (coproduct i) (sumRule i))
def truncCaseType (i : Nat) := arr (Other.truncType i) (arr (truncation i) (truncRule i))

theorem sumCaseChecked : Every .empty (sumCase 0 0) (sumCaseType 0 0) :=
  validate (by unfold accepts; decide +kernel)

theorem truncCaseChecked : Every .empty (truncCase 0 0) (truncCaseType 0 0) :=
  validate (by unfold accepts; decide +kernel)

def sumProof := app (sumCase 0) (Other.sumTerm 0)
def truncProof := app (truncCase 0) (Other.truncTerm 0)

theorem sumProofChecked : Every .empty (sumProof 0) (arr (coproduct 0) (sumRule 0) 0) :=
  sumCaseChecked.app Other.sumChecked

theorem truncProofChecked : Every .empty (truncProof 0) (arr (truncation 0) (truncRule 0) 0) :=
  truncCaseChecked.app Other.truncChecked

def sumOp (i : Nat) := Expr.two .app (shift i (sumProof 0)) (.basic (.sumElim i))
def truncOp (i : Nat) := Expr.two .app (shift i (truncProof 0)) (.basic (.truncElim i))

theorem sumTyped (Γ : Env) (i : Nat) : Judges Γ (sumOp i) (sumRule i 0) := by
  have h : Judges Γ (shift i (sumProof 0)) (arr (coproduct i) (sumRule i) 0) :=
    sumProofChecked.closed i Γ
  exact h.app (.basic (.sumElim i))

theorem truncTyped (Γ : Env) (i : Nat) : Judges Γ (truncOp i) (truncRule i 0) := by
  have h : Judges Γ (shift i (truncProof 0)) (arr (truncation i) (truncRule i) 0) :=
    truncProofChecked.closed i Γ
  exact h.app (.basic (.truncElim i))

def choose (i : Nat) :=
  lam (sumRule i) fun s => lam (truncRule i) fun z => lam (selfType i) fun prop =>
  lam (U i) fun p => lam (U i) fun q => lam (U i) fun t =>
  lam (arr p t) fun u => lam (arr q t) fun v =>
  lam (arr p (mere t)) fun hp => lam (arr q (mere t)) fun hq =>
    let isT := four z (plus p q) (mere t) (const (either p q) (app prop t))
      (five s p q (mere t) hp hq)
    four z (plus p q) t isT (five s p q t u v)

def chooseType (i : Nat) := arr (sumRule i) (arr (truncRule i) (arr (selfType i) (result i)))
theorem chooseChecked : Every .empty (choose 0 0) (chooseType 0 0) :=
  validate (by unfold accepts; decide +kernel)

def choice (i : Nat) := Expr.two .app
  (evaluate (shift i (choose 0 0)) (sumOp i) (truncOp i)) (shift i Selection.selfProof.read)

theorem choiceTyped (Γ : Env) (i : Nat) : Judges Γ (choice i) (result i 0) := by
  have h : Judges Γ (shift i (choose 0 0)) (chooseType i 0) := chooseChecked.closed i Γ
  have t : Judges Γ (shift i Selection.selfProof.read) (selfType i 0) := Selection.selfTyped.closed i Γ
  exact ((h.app (sumTyped Γ i)).app (truncTyped Γ i)).app t

end RSTT.FlatParameters.Derivation.Disjunction
