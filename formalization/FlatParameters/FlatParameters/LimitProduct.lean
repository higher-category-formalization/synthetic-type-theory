import FlatParameters.LimitTotal

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Limits
open Script Sorting

def matrix (n : Nat) (d : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script) :=
  d (U n) fun a => d (U n) fun b => d (arr a b) fun j =>
  d (U n) fun x => d (arr x (arr b (U n))) (k a b j x)
def rows (b p : Script) := piT b (app p)
def pull (a b j p : Script) := lam (rows b p) (along a j)
def relativeAt (a b j p : Script) :=
  eqv (rows b p) (rows a (along a j p)) (pull a b j p)
def byRow (a b j x u : Script) := piT x fun i => relativeAt a b j (app u i)
def allRows (b x u : Script) := lam b fun t => piT x fun i => bin u i t
def column (a w i : Script) := lam a fun t => bin w t i
def undo (a b j x u k : Script) :=
  let p := allRows b x u
  lam (rows a (along a j p)) fun w => lam b fun t => lam x fun i =>
    app (inverse (app k i) (column a w i)) t
def prodType (n : Nat) := matrix n piT fun a b j x u =>
  arr (byRow a b j x u) (relativeAt a b j (allRows b x u))

def lines (n : Nat) (d : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script → Script) :=
  matrix n d fun a b j x u => d (byRow a b j x u) (k a b j x u)
def prodLeftType (n : Nat) := lines n piT fun a b j x u k =>
  let p := allRows b x u
  triangles (rows b p) (undo a b j x u k) (pull a b j p)
def prodRightType (n : Nat) := lines n piT fun a b j x u k =>
  let p := allRows b x u
  triangles (rows a (along a j p)) (pull a b j p) (undo a b j x u k)

def toExt (ext a p f g : Script) := bin (bin ext a p) f g

def prodLeft (n : Nat) := lam (extType n) fun ext =>
  lines n lam fun a b j x u k =>
    let p := allRows b x u
    lam (rows b p) fun w =>
      let r := app (undo a b j x u k) (app (pull a b j p) w)
      app (toExt ext b p r w) (lam b fun t =>
        app (toExt ext x (lam x fun i => bin u i t) (app r t) (app w t)) (lam x fun i =>
          let d := app u i
          let y := column b w i
          let f := pull a b j d
          let v := app k i
          let q := unit (rows b d) f v y
          let z := inverse v (app f y)
          app (app (happly n b d z y) q) t))
def prodLeftInputs (n : Nat) := arr (extType n) (prodLeftType n)
theorem prodLeftTyped : Every .empty (prodLeft 0).read (prodLeftInputs 0).read :=
  verified (t := prodLeft 0) (a := prodLeftInputs 0) 80 (by unfold derivable; decide +kernel)


def prodLeftProof := app (prodLeft 0) extProof
theorem productLeftTyped : Every .empty prodLeftProof.read (prodLeftType 0).read :=
  prodLeftTyped.app funext
end Limits
end RSTT.FlatParameters.Derivation
