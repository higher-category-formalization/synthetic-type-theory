import FlatParameters.PairPaths
import FlatParameters.RhoArrow

/-! Path encoding on arbitrary endpoints in a total type, by the contractible code family. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Outer

def pathCode (x a i j u v : Script) := sig (path i j) fun p =>
  path (Derivation.transport 0 x a i u j p) v
def overPair (x a y z : Script) := pathCode x a (fst y) (fst z) (snd y) (snd z)
def encode (n : Nat) (x a y z : Script) :=
  let s := full x a
  let p := lam s (overPair x a y)
  let v := pair (overPair x a y y) (refl (fst y)) (refl (snd y))
  lam (path y z) (Derivation.transport n s p y v z)
def dataAt (n : Nat) (bind : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script) :=
  bind (U n) fun x => bind (arr x (U 0)) fun a => bind (full x a) fun y =>
  bind (full x a) (body x a y)
def conclusion (n : Nat) (x a y z : Script) :=
  eqv (path y z) (overPair x a y z) (encode n x a y z)
def allPairs (n : Nat) := dataAt n piT (conclusion n)

namespace Open
open TT.Form TT.Induction Disjunction
def claim (n : Nat) (x a y z : Form) :=
  let i := Form.fst y
  let u := Form.snd y
  isEquiv (eq y z) (PairPaths.code x a i (Form.fst z) u (Form.snd z))
    (Form.lam (eq y z) (TT.Induction.carry n (PairPaths.total x a)
      (PairPaths.motive x a i u) y (PairPaths.root x a i u) z))
def inputs (n : Nat) (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form) :=
  bind (Form.U n) fun x => bind (Form.arr x (Form.U 0)) fun a =>
  bind (PairPaths.total x a) fun y => bind (PairPaths.total x a) (body x a y)
def both (n : Nat) := Form.lam (PairPaths.coneType n) fun c =>
  Form.lam (PairPaths.system n) fun k => inputs n Form.lam fun x a y z =>
    let i := Form.fst y
    let u := Form.snd y
    six k (PairPaths.total x a) (PairPaths.motive x a i u) y (PairPaths.root x a i u)
      (four c x a i u) z
def bothArgs (n : Nat) := Form.arr (PairPaths.coneType n)
  (Form.arr (PairPaths.system n) (inputs n all (claim n)))
theorem bothChecked0 : Every .empty (both 0 0) (bothArgs 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem bothChecked1 : Every .empty (both 1 0) (bothArgs 1 0) :=
  validate (by unfold accepts; decide +kernel)
end Open
def anyPoints (n : Nat) :=
  evaluate (Open.both n 0) (PairPaths.cone n) (shift n systemProof.read)
theorem anyTyped0 (Γ : Env) : Judges Γ (anyPoints 0) (allPairs 0).read :=
  ((Open.bothChecked0.closed 0 Γ).app (PairPaths.coneTyped0 Γ)).app (identitySystem Γ 0)
theorem anyTyped1 (Γ : Env) : Judges Γ (anyPoints 1) (allPairs 1).read :=
  ((Open.bothChecked1.closed 0 Γ).app (PairPaths.coneTyped1 Γ)).app (identitySystem Γ 1)
end Outer
end RSTT.FlatParameters.Derivation.Promotion.Rho
