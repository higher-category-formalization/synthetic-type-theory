import FlatParameters.QinvRule
import FlatParameters.Contractions

/-! Turn two maps between propositions into an equivalence. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script

def bothType (i : Nat) := piT (U i) fun a => piT (U i) fun b =>
  arr (arr a b) (arr (arr b a) (arr (isProp a) (arr (isProp b) (equiv a b))))

def bothBody (i : Nat) := lam (qinvType i) fun qi =>
  lam (U i) fun a => lam (U i) fun b => lam (arr a b) fun f => lam (arr b a) fun g =>
  lam (isProp a) fun u => lam (isProp b) fun v =>
    let d := app (app (app (app qi a) b) f) g
    let l := lam a fun x => app (app u (app g (app f x))) x
    let r := lam b fun y => app (app v (app f (app g y))) y
    pair (equiv a b) f (app (app d l) r)

def bothInputs (i : Nat) := arr (qinvType i) (bothType i)
theorem bothBodyTyped : Every .empty (bothBody 0).read (bothInputs 0).read :=
  verified (t := bothBody 0) (a := bothInputs 0) 80 (by unfold derivable; decide +kernel)

def both (i : Nat) := Expr.two .app (shift i (bothBody 0).read) (qinvRule i).read

theorem bothTyped (Γ : Env) (i : Nat) : Judges Γ (both i) (bothType i).read := by
  have k : Judges Γ (shift i (bothBody 0).read) ((qinvType i).read.fn (bothType i).read) :=
    bothBodyTyped.closed i Γ
  exact k.applyFn (qinv Γ i)

end RSTT.FlatParameters.Derivation
