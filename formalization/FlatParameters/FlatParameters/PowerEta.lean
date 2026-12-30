import FlatParameters.PowerTransfer

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace PowerSplit
open Script
open SmallPower (apply5 call)

def enter (n : Nat) (k : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script) :=
  k (U 0) fun i => k (U n) fun x => k (arr x (U 0)) (body i x)
def row (i a v : Script) := piT i fun j => app a (app v j)
def full (x a : Script) := sig x (app a)
def packed (i x a : Script) := sig (arr i x) (row i a)
def unpack (i x a : Script) :=
  lam (arr i (full x a)) fun v =>
    pair (packed i x a) (lam i fun j => fst (app v j)) (lam i fun j => snd (app v j))
def combine (i x a : Script) := lam (packed i x a) fun z => lam i fun j =>
  pair (full x a) (app (fst z) j) (app (snd z) j)
def expand (i v : Script) := lam i (app v)
def loop (i x a v : Script) :=
  let t := packed i x a
  piT (row i a v) fun w => path (pair t (expand i v) (expand i w)) (pair t v w)
def etaType (n : Nat) := enter n piT fun i x a => piT (arr i x) (loop i x a)
def etaProof (n : Nat) := enter n lam fun i x a => lam (arr i x) fun v =>
  let t := packed i x a
  let b := arr i x
  let k := expand i v
  let m := lam b fun g => lam (path k g) fun _ => loop i x a g
  let s := lam (row i a k) fun w => ap (lam (row i a k) (pair t k)) (eta w)
  elim n b k m s v (eta v)
theorem etaProofChecked0 : Every .empty (etaProof 0).read (etaType 0).read :=
  verified (t:=etaProof 0) (a:=etaType 0) 100 (by unfold derivable; decide +kernel)

theorem etaProofChecked1 : Every .empty (etaProof 1).read (etaType 1).read :=
  verified (t:=etaProof 1) (a:=etaType 1) 100 (by unfold derivable; decide +kernel)



end PowerSplit
end RSTT.FlatParameters.Derivation
