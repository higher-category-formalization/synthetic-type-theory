import FlatParameters.CompareCaps

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Inverses
open Script Sorting

def turn (a t e d z l m r : Script) := sig (arr t z) fun u =>
  prod (agree a e u l) (sig m fun k => agree a d u (app r k))

def flattenType (i : Nat) := piT (U i) fun a => piT (U i) fun t =>
  piT (arr a t) fun e => piT (arr a t) fun d => piT (U i) fun z => piT z fun x =>
  piT (arr a z) fun l => piT (U i) fun m => piT (traces a z m) fun r =>
    arr (unitAt a m r x) (arr (contr m)
      (arr (turn a t e d z l m r) (closedFace a t e d z l x)))

def flattenBody (i : Nat) := lam (closeType i) fun k =>
  lam (U i) fun a => lam (U i) fun t => lam (arr a t) fun e => lam (arr a t) fun d =>
  lam (U i) fun z => lam z fun x => lam (arr a z) fun l =>
  lam (U i) fun m => lam (traces a z m) fun r => lam (unitAt a m r x) fun j =>
  lam (contr m) fun c => lam (turn a t e d z l m r) fun w =>
    let u := fst w
    let g := snd (snd w)
    let p := bin (bin (bin (bin k a z) m r) x j) c (fst g)
    let v := lam a fun y => joinPath i z (app u (app d y)) (bin r (fst g) y) x
      (app (snd g) y) (app p y)
    pair (closedFace a t e d z l x) u (pair (prod (agree a e u l) (cap a d u x)) (fst (snd w)) v)
def flattenInputs (i : Nat) := arr (closeType i) (flattenType i)

theorem flattenBodyTyped : Every .empty (flattenBody 0).read (flattenInputs 0).read :=
  verified (t := flattenBody 0) (a := flattenInputs 0) 80 (by unfold derivable; decide +kernel)


def flattenProof := app (flattenBody 0) (close 0)
theorem flattenTyped : Every .empty flattenProof.read (flattenType 0).read :=
  flattenBodyTyped.app closeTyped

end Inverses
end RSTT.FlatParameters.Derivation
