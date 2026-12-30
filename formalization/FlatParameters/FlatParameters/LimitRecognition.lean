import FlatParameters.LimitBoundary

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Limits
open Script Sorting

def cls (n : Nat) (a b j t f g : Script) :=
  encodePath n (arr b t) (lam (arr b t) (edge a j f)) f (reflAt a j f) g
def evalP (n : Nat) (b t f g : Script) :=
  happly n b (lam b fun _ => t) f g
def restrict (a b j f g : Script) := lam (hom b f g) (along a j)

def commute (n : Nat) (a b j t f g p : Script) :=
  path (app (restrict a b j f g) (app (evalP n b t f g) p)) (app (cls n a b j t f g) p)

def commuteType (n : Nat) := params n piT fun a b j t _ =>
  let x := arr b t
  piT x fun f => piT x fun g => piT (path f g) (commute n a b j t f g)
def square (n : Nat) := params n lam fun a b j t _ =>
  let x := arr b t
  lam x fun f => lam x fun g => lam (path f g) fun p =>
    elim n x f (lam x fun y => lam (path f y) (commute n a b j t f y))
      (refl (reflAt a j f)) g p
def recognitionType (n : Nat) := params n piT fun a b j t _ =>
  let x := arr b t
  piT x fun f => piT x fun g => eqv (path f g) (edge a j f g) (cls n a b j t f g)
def recognizeBody (n : Nat) := lam (systemType n) fun h => lam (coneType n) fun c =>
  params n lam fun a b j t e =>
    let x := arr b t
    lam x fun f =>
      let d := bin (bin h x (lam x (edge a j f))) f (reflAt a j f)
      app d (bin (bin (bin c a b) j t) e f)
def recognizeInputs (n : Nat) := arr (systemType n) (arr (coneType n) (recognitionType n))

theorem squareTyped : Every .empty (square 0).read (commuteType 0).read :=
  verified (t := square 0) (a := commuteType 0) 80 (by unfold derivable; decide +kernel)

theorem recognizeBodyTyped : Every .empty (recognizeBody 0).read (recognizeInputs 0).read :=
  verified (t := recognizeBody 0) (a := recognizeInputs 0) 80 (by unfold derivable; decide +kernel)


def recognition := Expr.two .app (.two .app (recognizeBody 0).read systemProof.read) coneOp
theorem recognitionTyped : Every .empty recognition (recognitionType 0).read :=
  (recognizeBodyTyped.app systemTyped).app coneTyped
end Limits
end RSTT.FlatParameters.Derivation
