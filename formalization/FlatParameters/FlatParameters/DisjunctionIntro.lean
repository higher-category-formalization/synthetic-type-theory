import FlatParameters.DisjunctionChoice

/-! Introductions into the actual truncated sum. -/
namespace RSTT.FlatParameters.Derivation.Disjunction
open TT TT.Form TT.Induction
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def inclusions (p q : Form) := Form.prod (arr p (either p q)) (arr q (either p q))

def introType (i : Nat) := all (U i) fun p => all (U i) (inclusions p)

def introTerm (i : Nat) := lam (coproduct i) fun s => lam (truncation i) fun z =>
  lam (U i) fun p => lam (U i) fun q =>
    let l := fst (two s p q)
    let r := fst (snd (two s p q))
    let j := fst (app z (plus p q))
    pair (inclusions p q) (lam p fun x => app j (app l x)) (lam q fun y => app j (app r y))

def introInputs (i : Nat) := arr (coproduct i) (arr (truncation i) (introType i))
theorem introChecked : Every .empty (introTerm 0 0) (introInputs 0 0) :=
  validate (by unfold accepts; decide +kernel)

def introOp (i : Nat) :=
  evaluate (shift i (introTerm 0 0)) (.basic (.sumElim i)) (.basic (.truncElim i))

theorem introTyped (Γ : Env) (i : Nat) : Judges Γ (introOp i) (introType i 0) := by
  have t : Judges Γ (shift i (introTerm 0 0)) (introInputs i 0) := introChecked.closed i Γ
  exact (t.app (.basic (.sumElim i))).app (.basic (.truncElim i))

end RSTT.FlatParameters.Derivation.Disjunction
