import FlatParameters.RelativeGluePathsInd

/-! Contractibility of the space of extensions equipped with a
pointwise path to the prescribed boundary of a fixed section. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

namespace PathRestriction
open Script Sorting
open Limits (rows pull relativeAt edge reflAt)

def params (n : Nat) (k : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script → Script) :=
  k (U n) fun a => k (U n) fun b => k (arr a b) fun j =>
    k (arr b (U n)) fun t => k (relativeAt a b j t) (body a b j t)

def principle (n : Nat) :=
  piT (U n) fun a => piT (arr a (U n)) fun p => piT (U n) fun x =>
  piT (arr x (rows a p)) fun r => arr (eqv x (rows a p) r)
  (piT (piT x fun f => piT x fun g => arr (hom a (app r f) (app r g)) (U n)) fun m =>
    arr (piT x fun g => app (bin m g g) (lam a fun i => refl (app (app r g) i)))
      (piT x fun f => piT x fun g => piT (hom a (app r f) (app r g)) (app (bin m f g))))

theorem principleTyped : Every .empty inductionOp (principle 0).read := inductionReady

def cone (a b j t f : Script) := sig (rows b t) (edge a j f)
def mark (a b j t f g r : Script) := pair (cone a b j t f) g r
def apex (a b j t f : Script) := mark a b j t f f (reflAt a j f)
def motive (a b j t : Script) := lam (rows b t) fun f => lam (rows b t) fun g =>
  lam (edge a j f g) fun r => path (apex a b j t f) (mark a b j t f g r)

def coneType (n : Nat) := params n piT fun a b j t _ =>
  piT (rows b t) fun f => contr (cone a b j t f)
def coneBody (n : Nat) := lam (principle n) fun k =>
  params n lam fun a b j t e =>
    let x := rows b t
    let d := app (bin (bin k a (Limits.along a j t)) x (pull a b j t)) e
    let m := bin d (motive a b j t) (lam x fun g => refl (apex a b j t g))
    lam x fun f =>
      let z := cone a b j t f
      let h := lam x fun g => lam (edge a j f g) fun r => app (bin m f g) r
      pair (contr z) (apex a b j t f)
        (lam z fun v => split v (lam z (path (apex a b j t f))) h)
def coneInputs (n : Nat) := arr (principle n) (coneType n)
theorem coneBodyTyped : Every .empty (coneBody 0).read (coneInputs 0).read :=
  verified (t := coneBody 0) (a := coneInputs 0) 80 (by unfold derivable; decide +kernel)

def coneOp := Expr.two .app (coneBody 0).read inductionOp
theorem coneTyped : Every .empty coneOp (coneType 0).read := coneBodyTyped.app principleTyped
end PathRestriction
end RSTT.FlatParameters.Derivation
