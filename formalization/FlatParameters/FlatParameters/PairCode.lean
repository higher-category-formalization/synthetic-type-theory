import FlatParameters.PairEngine

namespace RSTT.FlatParameters.Derivation.PairPaths
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

def total (x a : Form) := Form.sum x (app a)
def put (x a i u : Form) := pair (total x a) i u
def paths (x a i j u v : Form) := eq (put x a i u) (put x a j v)
def code (x a i j u v : Form) := Form.sum (eq i j) fun p => eq (carry 0 x a i u j p) v
def motive (x a i u : Form) := lam (total x a) fun z =>
  code x a i (fst z) u (snd z)
def root (x a i u : Form) := pair (code x a i i u u) (refl i) (refl u)
def encode (n : Nat) (x a i j u v : Form) := lam (paths x a i j u v) fun e =>
  carry n (total x a) (motive x a i u) (put x a i u) (root x a i u) (put x a j v) e
def withPair (n : Nat) (k : Disjunction.Binder)
    (m : Form → Form → Form → Form → Form → Form → Form) :=
  k (U n) fun x => k (arr x (U 0)) fun a => k x fun i => k x fun j =>
    k (app a i) fun u => k (app a j) (m x a i j u)
def statement (n : Nat) := withPair n all fun x a i j u v =>
  isEquiv (paths x a i j u v) (code x a i j u v) (encode n x a i j u v)
def project (x a : Form) := lam (total x a) fst
def law (n : Nat) (x a i u z e : Form) :=
  let result := carry n (total x a) (motive x a i u) (put x a i u) (root x a i u) z e
  eq (fst result) (ap (project x a) e)
def projRule (n : Nat) := withPair n all fun x a i j u v =>
  all (paths x a i j u v) fun e =>
    eq (fst (app (encode n x a i j u v) e)) (ap (project x a) e)
def projBody (n : Nat) := withPair n lam fun x a i j u v =>
  let w := put x a i u
  let b := total x a
  let m := lam b fun z => lam (eq w z) (law n x a i u z)
  lam (paths x a i j u v) fun e =>
    induction n b w m (refl (refl i)) (put x a j v) e
theorem projBodyTyped0 : Every .empty (projBody 0 0) (projRule 0 0) :=
  checked (by unfold valid; decide +kernel)

theorem projBodyTyped1 : Every .empty (projBody 1 0) (projRule 1 0) :=
  checked (by unfold valid; decide +kernel)



end RSTT.FlatParameters.Derivation.PairPaths
