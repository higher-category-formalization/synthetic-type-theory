import FlatParameters.BoundaryReturns

/-! Attach a label in the target to a point in a fiber. Eliminate the pair before using path induction, so the operation computes at a pair of reflexive data. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Vertical
open Script Sorting

def along (t _b r d : Script) := sig t fun u => app d (app r u)
def full (b d : Script) := sig b (app d)
def project (t b r d : Script) := lam (along t b r d) fun w =>
  pair (full b d) (app r (fst w)) (snd w)
def over (t b r d z : Script) := fiberT (along t b r d) (project t b r d) z

def decorate (i : Nat) (t b r d z v : Script) :=
  let x := fst v
  let k := app r x
  let atX := lam b fun y => lam (path k y) fun _ =>
    piT (app d y) fun u => over t b r d (pair (full b d) y u)
  let base := lam (app d k) fun u =>
    let w := pair (along t b r d) x u
    let l := pair (full b d) k u
    pair (over t b r d l) w (refl l)
  app (elim i b k atX base (fst z) (snd v)) (snd z)

def params (i : Nat) (bind : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script → Script) :=
  bind (U i) fun t => bind (U i) fun b => bind (arr t b) fun r =>
    bind (arr b (U i)) fun d => bind (full b d) (body t b r d)
def decType (i : Nat) := params i piT fun t b r d z =>
  arr (fiberT t r (fst z)) (over t b r d z)

def dec (i : Nat) := params i lam fun t b r d z =>
  let ty := full b d
  let goal := fun y => arr (fiberT t r (fst y)) (over t b r d y)
  split z (lam ty goal) (lam b fun y => lam (app d y) fun u =>
    lam (fiberT t r y) fun v => decorate i t b r d (pair ty y u) v)

theorem decTyped : Every .empty (dec 0).read (decType 0).read :=
  verified (t := dec 0) (a := decType 0) 80 (by unfold derivable; decide +kernel)



end Vertical
end RSTT.FlatParameters.Derivation
