import FlatParameters.JoinContraction
import FlatParameters.JoinRecursor

/-! Pass from a recursor on a join to one on a truncated sum.
Both computations hold at any witness of the disjunction. -/
namespace RSTT.FlatParameters.Derivation.Disjunction
open TT TT.Form TT.Induction
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def computesOn (p w f h : Form) := all p fun x => all w fun z => eq (app h z) (app f x)

def answer (p q a f k : Form) :=
  let w := either p q
  sum (arr w a) fun h => Form.prod (computesOn p w f h) (computesOn q w k h)

def solution (i : Nat) (p q : Form) :=
  arr (mere p) (arr (mere q) (maps i all p q fun a f k _ => answer p q a f k))

def logicalType (i : Nat) := all (U i) fun p => all (U i) fun q => solution i p q

def transfer (i : Nat) :=
  lam (result i) fun s =>
  lam (U i) fun p => lam (U i) fun q => lam (U i) fun t =>
  lam (arr p t) fun l => lam (arr q t) fun r =>
  lam (arr p (mere t)) fun lp => lam (arr q (mere t)) fun rp =>
  lam (U i) fun a => lam (arr p a) fun f => lam (arr q a) fun k =>
  lam (mapped p q t l r a f k) fun u =>
    let w := either p q
    let j := two (five s p q t l r) lp rp
    let h := lam w fun z => app (fst u) (app j z)
    let b := lam p fun x => lam w fun z =>
      chain i a (app h z) (app (fst u) (app l x)) (app f x)
        (ap (fst u) (three lp x (app j z) (app l x))) (app (fst (snd u)) x)
    let c := lam q fun y => lam w fun z =>
      chain i a (app h z) (app (fst u) (app r y)) (app k y)
        (ap (fst u) (three rp y (app j z) (app r y))) (app (snd (snd u)) y)
    pair (answer p q a f k) h
      (pair (Form.prod (computesOn p w f h) (computesOn q w k h)) b c)

def transferType (i : Nat) :=
  all (U i) fun p => all (U i) fun q => all (U i) fun t =>
  all (arr p t) fun l => all (arr q t) fun r =>
  arr (arr p (mere t)) (arr (arr q (mere t))
    (all (U i) fun a => all (arr p a) fun f => all (arr q a) fun k =>
      arr (mapped p q t l r a f k) (answer p q a f k)))

def transferInputs (i : Nat) := arr (result i) (transferType i)

theorem transferChecked : Every .empty (transfer 0 0) (transferInputs 0 0) :=
  validate (by unfold accepts; decide +kernel)

def transferable (i : Nat) := Expr.two .app (shift i (transfer 0 0)) (choice i)
theorem transferableTyped (Γ : Env) (i : Nat) :
    Judges Γ (transferable i) (transferType i 0) := by
  have v : Judges Γ (shift i (transfer 0 0)) (transferInputs i 0) := transferChecked.closed i Γ
  exact v.app (choiceTyped Γ i)

end RSTT.FlatParameters.Derivation.Disjunction
