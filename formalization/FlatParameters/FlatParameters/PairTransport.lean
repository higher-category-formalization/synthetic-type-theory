import FlatParameters.Funext

/-! Transport a dependent function in the second component of a
pair. At a reflexive first path the comparison uses Πη on that
function, so downstream η-expansions need no computation rule. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script

def displayFn (b p y : Script) := piT b (app (app p y))
def liftResult (a b p x y h : Script) :=
  let d := sig a (displayFn b p)
  sig (displayFn b p x) fun v =>
    path (pair d x (lam b (app v))) (pair d y h)
def pairTransportType (i : Nat) := piT (U i) fun a => piT (U i) fun b =>
  piT (arr a (arr b (U i))) fun p => piT a fun x => piT a fun y =>
  arr (path x y) (piT (displayFn b p y) (liftResult a b p x y))

def pairTransport (i : Nat) := lam (U i) fun a => lam (U i) fun b =>
  lam (arr a (arr b (U i))) fun p => lam a fun x => lam a fun y =>
  lam (path x y) fun q =>
  let d := sig a (displayFn b p)
  let k := displayFn b p x
  let m := lam a fun t => lam (path x t) fun _ =>
    piT (displayFn b p t) (liftResult a b p x t)
  let base := lam k fun h =>
    pair (liftResult a b p x x h) h (ap (lam k (pair d x)) (eta h))
  elim i a x m base y q

theorem pairTransportTyped :
    Every .empty (pairTransport 0).read (pairTransportType 0).read :=
  verified (t := pairTransport 0) (a := pairTransportType 0) 80 (by unfold derivable; decide +kernel)
end RSTT.FlatParameters.Derivation
