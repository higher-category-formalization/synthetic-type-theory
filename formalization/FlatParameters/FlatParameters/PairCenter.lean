import FlatParameters.PairCode

namespace RSTT.FlatParameters.Derivation.PairPaths
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

def baseAt (n : Nat) (k : Disjunction.Binder)
    (m : Form → Form → Form → Form → Form) :=
  k (U n) fun x => k (arr x (U 0)) fun a => k x fun i => k (app a i) (m x a i)
def bundle (x a i u : Form) := Form.sum (total x a) (app (motive x a i u))
def center (x a i u : Form) :=
  pair (bundle x a i u) (put x a i u) (root x a i u)
def packet (x a i u j p v q : Form) :=
  pair (bundle x a i u) (put x a j v) (pair (code x a i j u v) p q)
def contract (x a i u j p v q : Form) :=
  eq (center x a i u) (packet x a i u j p v q)
def onBase (x a i u : Form) := all (app a i) fun v =>
  all (eq u v) (contract x a i u i (refl i) v)
def originType (n : Nat) := baseAt n all onBase
def origin (n : Nat) := baseAt n lam fun x a i u =>
  let b := app a i
  let m := lam b fun v => lam (eq u v) (contract x a i u i (refl i) v)
  lam b fun v => lam (eq u v) fun q => induction n b u m (refl (center x a i u)) v q
theorem originTyped0 : Every .empty (origin 0 0) (originType 0 0) :=
  validate (by unfold accepts; decide +kernel)

theorem originTyped1 : Every .empty (origin 1 0) (originType 1 0) :=
  validate (by unfold accepts; decide +kernel)


def underPath (x a i u j p : Form) := all (app a j) fun v =>
  all (eq (carry 0 x a i u j p) v) (contract x a i u j p v)
def pointType (n : Nat) := baseAt n all fun x a i u =>
  all x fun j => all (eq i j) (underPath x a i u j)
def pointArgs (n : Nat) := arr (originType n) (pointType n)
def pointBody (n : Nat) := lam (originType n) fun h =>
  baseAt n lam fun x a i u =>
    let m := lam x fun j => lam (eq i j) (underPath x a i u j)
    lam x fun j => lam (eq i j) fun p => induction n x i m (four h x a i u) j p
theorem pointBodyTyped0 : Every .empty (pointBody 0 0) (pointArgs 0 0) :=
  validate (by unfold accepts; decide +kernel)

theorem pointBodyTyped1 : Every .empty (pointBody 1 0) (pointArgs 1 0) :=
  validate (by unfold accepts; decide +kernel)



def point (n : Nat) := app (pointBody n) (origin n)
theorem pointTyped0 : Every .empty (point 0 0) (pointType 0 0) := pointBodyTyped0.app originTyped0
theorem pointTyped1 : Every .empty (point 1 0) (pointType 1 0) := pointBodyTyped1.app originTyped1
end RSTT.FlatParameters.Derivation.PairPaths
