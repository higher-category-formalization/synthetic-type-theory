import FlatParameters.TotalMap
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script

def through (a f v : Script) := lam a fun x => select v (app f x)

def throughType (i : Nat) := piT (U i) fun a => piT (U i) fun b => piT (U i) fun c =>
  piT (arr a c) fun f => piT (arr b c) fun g =>
  arr (eqv a c f) (arr (eqv b c g) (equiv a b))

def throughLaw (i : Nat) (a c f g u v : Script) := lam a fun x =>
  let y := app f x
  let z := fst (app v y)
  let inverse := lam c (select u)
  let p := ap inverse (snd z)
  joinPath i a (select u (app g (fst z))) (select u y) x p (selectedLeft a f u x)

def throughBody (i : Nat) := lam (qinvType i) fun convert =>
  lam (U i) fun a => lam (U i) fun b => lam (U i) fun c =>
  lam (arr a c) fun f => lam (arr b c) fun g =>
  lam (eqv a c f) fun u => lam (eqv b c g) fun v =>
  let front := through a f v
  let back := through b g u
  let given := app (app (app (app convert a) b) front) back
  pair (equiv a b) front
    (app (app given (throughLaw i a c f g u v)) (throughLaw i b c g f v u))

def throughInputs (i : Nat) := arr (qinvType i) (throughType i)
theorem throughBodyTyped :
    Every .empty (throughBody 0).read (throughInputs 0).read :=
  verified (t := throughBody 0) (a := throughInputs 0) 80 (by unfold derivable; decide +kernel)

def throughProof (i : Nat) := Expr.two .app (shift i (throughBody 0).read) (qinvRule i).read

theorem throughTyped (Γ : Env) (i : Nat) : Judges Γ (throughProof i) (throughType i).read := by
  have t : Judges Γ (shift i (throughBody 0).read) ((qinvType i).read.fn (throughType i).read) :=
    throughBodyTyped.closed i Γ
  exact t.applyFn (qinv Γ i)

end RSTT.FlatParameters.Derivation
