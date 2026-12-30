import FlatParameters.Through
import FlatParameters.Choice
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script
def totalPackedType (i : Nat) := piT (U i) fun a =>
  piT (arr a (U i)) fun p => piT (arr a (U i)) fun q =>
  piT (eachMap a p q) fun k => arr (eachEquiv a p q k)
    (equiv (sig a (app p)) (sig a (app q)))

def totalPacked (i : Nat) := lam (totalType i) fun tot =>
  lam (U i) fun a => lam (arr a (U i)) fun p => lam (arr a (U i)) fun q =>
  lam (eachMap a p q) fun k => lam (eachEquiv a p q k) fun h =>
    pair (equiv (sig a (app p)) (sig a (app q))) (totalAct a p q k)
      (app (app (app (app (app tot a) p) q) k) h)

def choicePackedType (i : Nat) := families i fun a p q =>
  equiv (combine a p q) (collect a p q)

def choicePacked (i : Nat) := lam (choiceType i) fun ch =>
  lam (U i) fun a => lam (arr a (U i)) fun p => lam (familyType i a p) fun q =>
  pair (equiv (combine a p q) (collect a p q)) (gather a p q) (app (app (app ch a) p) q)

def spanType (i : Nat) := piT (U i) fun a => piT (U i) fun b => piT (U i) fun c =>
  arr (equiv a c) (arr (equiv b c) (equiv a b))

def spanBody (i : Nat) := lam (throughType i) fun join =>
  lam (U i) fun a => lam (U i) fun b => lam (U i) fun c =>
  lam (equiv a c) fun u => lam (equiv b c) fun v =>
    let x := app (app (app join a) b) c
    app (app (app (app x (fst u)) (fst v)) (snd u)) (snd v)


def totalPackedInputs (i : Nat) := arr (totalType i) (totalPackedType i)
theorem totalPackedDeriv : Every .empty (totalPacked 0).read (totalPackedInputs 0).read :=
  verified (t := totalPacked 0) (a := totalPackedInputs 0) 80 (by unfold derivable; decide +kernel)

def totalPackedProof (i : Nat) := Expr.two .app (shift i (totalPacked 0).read) (totalProof i)
theorem totalPackedTyped (Γ : Env) (i : Nat) :
    Judges Γ (totalPackedProof i) (totalPackedType i).read := by
  have t : Judges Γ (shift i (totalPacked 0).read) ((totalType i).read.fn (totalPackedType i).read) :=
    totalPackedDeriv.closed i Γ
  exact t.applyFn (totalTyped Γ i)

def choicePackedInputs (i : Nat) := arr (choiceType i) (choicePackedType i)
theorem choicePackedDeriv : Every .empty (choicePacked 0).read (choicePackedInputs 0).read :=
  verified (t := choicePacked 0) (a := choicePackedInputs 0) 80 (by unfold derivable; decide +kernel)

def choicePackedProof (i : Nat) := Expr.two .app (shift i (choicePacked 0).read) (choiceProof i)
theorem choicePackedTyped (Γ : Env) (i : Nat) :
    Judges Γ (choicePackedProof i) (choicePackedType i).read := by
  have t : Judges Γ (shift i (choicePacked 0).read) ((choiceType i).read.fn (choicePackedType i).read) :=
    choicePackedDeriv.closed i Γ
  exact t.applyFn (choiceTyped Γ i)

def spanBodyInputs (i : Nat) := arr (throughType i) (spanType i)
theorem spanBodyDeriv : Every .empty (spanBody 0).read (spanBodyInputs 0).read :=
  verified (t := spanBody 0) (a := spanBodyInputs 0) 80 (by unfold derivable; decide +kernel)

def spanBodyProof (i : Nat) := Expr.two .app (shift i (spanBody 0).read) (throughProof i)
theorem spanBodyTyped (Γ : Env) (i : Nat) :
    Judges Γ (spanBodyProof i) (spanType i).read := by
  have t : Judges Γ (shift i (spanBody 0).read) ((throughType i).read.fn (spanType i).read) :=
    spanBodyDeriv.closed i Γ
  exact t.applyFn (throughTyped Γ i)

end RSTT.FlatParameters.Derivation
