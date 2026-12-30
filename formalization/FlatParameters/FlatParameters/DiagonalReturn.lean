import FlatParameters.EndpointEquivalence

/-! Two path calculations for the inverse diagrams. Only the target of the common edge is needed. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Inverses
open Script Sorting

def constant (a f x : Script) := piT a fun u => path (app f u) x
def traces (a z m : Script) := arr m (arr a z)
def unitAt (a m r x : Script) := sig m fun j => constant a (app r j) x
def closeType (i : Nat) := piT (U i) fun a => piT (U i) fun z => piT (U i) fun m =>
  piT (traces a z m) fun r => piT z fun x =>
    arr (unitAt a m r x) (arr (contr m) (piT m fun j => constant a (app r j) x))

def close (i : Nat) := lam (U i) fun a => lam (U i) fun z => lam (U i) fun m =>
  lam (traces a z m) fun r => lam z fun x =>
  lam (unitAt a m r x) fun h => lam (contr m) fun c => lam m fun j =>
    let p := app (snd c) (fst h)
    let q := joinPath i m (fst h) (fst c) j (reversePath i m (fst c) (fst h) p) (app (snd c) j)
    transport i m (lam m fun k => constant a (app r k) x) (fst h) (snd h) j q

def agree (a e u f : Script) := piT a fun t => path (app u (app e t)) (app f t)
def cap (a d u x : Script) := piT a fun t => path (app u (app d t)) x

def cutArgs (i : Nat) (b : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script → Script → Script) :=
  b (U i) fun a => b (U i) fun t => b (arr a t) fun e => b (arr a t) fun d =>
  b (U i) fun z => b (arr t z) fun u => b z (k a t e d z u)
def endType (i : Nat) := cutArgs i piT fun a t e d z u x =>
  piT (arr a z) fun l => piT z fun y => piT a fun b =>
  arr (cap a d u x) (arr (agree a e u l) (arr (path (app l b) y)
    (arr (piT t fun v => piT t fun w => path (app u v) (app u w)) (path x y))))

def endProof (i : Nat) := cutArgs i lam fun a t e d z u x =>
  lam (arr a z) fun l => lam z fun y => lam a fun b =>
  lam (cap a d u x) fun q => lam (agree a e u l) fun r =>
  lam (path (app l b) y) fun g =>
  lam (piT t fun v => piT t fun w => path (app u v) (app u w)) fun h =>
    let p := app u (app d b)
    let w := app u (app e b)
    let tail := joinPath i z w (app l b) y (app r b) g
    let all := joinPath i z p w y (bin h (app d b) (app e b)) tail
    joinPath i z x p y (reversePath i z p x (app q b)) all

theorem closeTyped : Every .empty (close 0).read (closeType 0).read :=
  verified (t := close 0) (a := closeType 0) 80 (by unfold derivable; decide +kernel)

theorem endProofTyped : Every .empty (endProof 0).read (endType 0).read :=
  verified (t := endProof 0) (a := endType 0) 80 (by unfold derivable; decide +kernel)



end Inverses
end RSTT.FlatParameters.Derivation
