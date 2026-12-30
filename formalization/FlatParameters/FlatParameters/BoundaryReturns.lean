import FlatParameters.PointedBoundary

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Vertical
open Script Sorting

def endpoints (s p x : Script) := prod (fiberT s p x) (fiberT s p x)
def toPair (i : Nat) (s a p x : Script) :=
  lam (flagged s p x) fun z =>
    pair (endpoints s p x) (start s p x (fst z) (snd z))
      (finish i s a p x (fst z) (snd z))
def fromPair (i : Nat) (s a p x : Script) :=
  lam (endpoints s p x) fun z => label i s a p x (fst z) (snd z)

def repack (s p x v : Script) :=
  let d := fiberT s p x
  split v (lam d fun w => path (pair d (fst w) (snd w)) w)
    (lam s fun f => lam (path (app p f) x) fun r => refl (pair d f r))

def firstType (i : Nat) := context i piT fun s a p x =>
  let d := fiberT s p x
  piT d fun v => piT d fun w =>
    path (start s p x (span i s a p x v w) (snd v)) v
def first (i : Nat) := context i lam fun s _ p x =>
  let d := fiberT s p x
  lam d fun v => lam d fun _ => repack s p x v

def secondType (i : Nat) := context i piT fun s a p x =>
  let d := fiberT s p x
  piT d fun v => piT d fun w =>
    path (finish i s a p x (span i s a p x v w) (snd v)) w
def second (i : Nat) := lam (unlinkType i) fun cancel =>
  context i lam fun s a p x =>
    let d := fiberT s p x
    lam d fun v => lam d fun w =>
      let k := bin (bin (bin cancel a (app p (fst v))) (app p (fst w)) x) (snd v) (snd w)
      let l := ap (lam (path (app p (fst w)) x) (pair d (fst w))) k
      let u := finish i s a p x (span i s a p x v w) (snd v)
      joinPath i d u (pair d (fst w) (snd w)) w l (repack s p x w)

def secondInputs (i : Nat) := arr (unlinkType i) (secondType i)
theorem firstTyped : Every .empty (first 0).read (firstType 0).read :=
  verified (t := first 0) (a := firstType 0) 80 (by unfold derivable; decide +kernel)

theorem secondTyped : Every .empty (second 0).read (secondInputs 0).read :=
  verified (t := second 0) (a := secondInputs 0) 80 (by unfold derivable; decide +kernel)


def returned := app (second 0) (unlink 0)
theorem returnedTyped : Every .empty returned.read (secondType 0).read :=
  secondTyped.app unlinkTyped
end Vertical
end RSTT.FlatParameters.Derivation
