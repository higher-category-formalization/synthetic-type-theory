import FlatParameters.LimitCancel
import FlatParameters.RelativeLocal

/-! The total space of boundary homotopies from a given diagram is contractible. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Limits
open Script Sorting

def along (a j f : Script) := lam a fun i => app f (app j i)
def pre (a b j t : Script) := lam (arr b t) (along a j)
def orth (a b j t : Script) := eqv (arr b t) (arr a t) (pre a b j t)
def edge (a j f g : Script) := hom a (along a j f) (along a j g)
def reflAt (a j f : Script) := lam a fun i => refl (app f (app j i))

def params (n : Nat) (k : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script → Script) :=
  k (U n) fun a => k (U n) fun b => k (arr a b) fun j =>
    k (U n) fun t => k (orth a b j t) (body a b j t)

def inductionType (n : Nat) := params n piT fun a b j t _ =>
  let x := arr b t
  piT (piT x fun f => piT x fun g => arr (hom a (app (pre a b j t) f) (app (pre a b j t) g)) (U n)) fun p =>
    arr (piT x fun g => app (bin p g g) (lam a fun i => refl (app (app (pre a b j t) g) i)))
      (piT x fun f => piT x fun g => piT (hom a (app (pre a b j t) f) (app (pre a b j t) g)) (app (bin p f g)))

theorem inductionReady : Every .empty Relative.localOp (inductionType 0).read :=
  Relative.localReady

def cone (a b j t f : Script) := sig (arr b t) (edge a j f)
def mark (a b j t f g r : Script) := pair (cone a b j t f) g r
def apex (a b j t f : Script) := mark a b j t f f (reflAt a j f)
def motive (a b j t : Script) := lam (arr b t) fun f => lam (arr b t) fun g =>
  lam (edge a j f g) fun r => path (apex a b j t f) (mark a b j t f g r)

def coneType (n : Nat) := params n piT fun a b j t _ =>
  piT (arr b t) fun f => contr (cone a b j t f)
def coneBody (n : Nat) := lam (inductionType n) fun k =>
  params n lam fun a b j t e =>
    let x := arr b t
    let d := app (bin (bin k a b) j t) e
    let m := bin d (motive a b j t) (lam x fun g => refl (apex a b j t g))
    lam x fun f =>
      let z := cone a b j t f
      let h := lam x fun g => lam (edge a j f g) fun r => app (bin m f g) r
      pair (contr z) (apex a b j t f)
        (lam z fun v => split v (lam z (path (apex a b j t f))) h)
def coneInputs (n : Nat) := arr (inductionType n) (coneType n)
theorem coneBodyTyped : Every .empty (coneBody 0).read (coneInputs 0).read :=
  verified (t := coneBody 0) (a := coneInputs 0) 80 (by unfold derivable; decide +kernel)


def coneOp := Expr.two .app (coneBody 0).read Relative.localOp
theorem coneTyped : Every .empty coneOp (coneType 0).read := coneBodyTyped.app inductionReady
end Limits
end RSTT.FlatParameters.Derivation
