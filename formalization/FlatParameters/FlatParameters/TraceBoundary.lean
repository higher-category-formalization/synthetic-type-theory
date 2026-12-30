import FlatParameters.MarkedTrace

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Segment
open Script Sorting

def endpts (z b : Script) := arr z (arr z b)
def honest (b z l f g : Script) :=
  piT b fun u => piT z fun v => piT z fun w =>
    arr (path (app f u) v) (arr (path (app g u) w) (path u (bin l v w)))
def round (b _z l f g : Script) :=
  piT b fun u => path (bin l (app f u) (app g u)) u
def coords (_b z l f : Script) := piT z fun x => piT z fun y =>
  path (app f (bin l x y)) y
def signature (n : Nat) (bind : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script) :=
  bind (U n) fun b => bind (U n) fun z => bind (endpts z b) fun l =>
  bind (arr b z) fun f => bind (arr b z) (k b z l f)

def honestType (n : Nat) := Segment.signature n piT fun b z l f g =>
  arr (round b z l f g) (honest b z l f g)
def honestProof (n : Nat) := Segment.signature n lam fun b z l f g =>
  lam (round b z l f g) fun r => lam b fun u => lam z fun v => lam z fun w =>
  lam (path (app f u) v) fun p => lam (path (app g u) w) fun q =>
    let t := bin l (app f u) (app g u)
    let k := bin l v (app g u)
    let m := bin l v w
    let y := ap (lam z fun x => bin l x (app g u)) p
    let l' := joinPath n b t k m y (ap (app l v) q)
    joinPath n b u t m (reversePath n b t u (app r u)) l'

def rlabel (n : Nat) (s a p x : Script) :=
  lam (fiberT s p x) fun v => lam (fiberT s p x) (Vertical.label n s a p x v)
def lhs (s p x : Script) := lam (Vertical.flagged s p x) fun t =>
  Vertical.start s p x (fst t) (snd t)
def rhs (n : Nat) (s a p x : Script) := lam (Vertical.flagged s p x) fun t =>
  Vertical.finish n s a p x (fst t) (snd t)

def roundType (n : Nat) := Vertical.context n piT fun s a p x =>
  round (Vertical.flagged s p x) (fiberT s p x) (rlabel n s a p x) (lhs s p x) (rhs n s a p x)

def roundBody (n : Nat) := lam (Vertical.reconstructType n) fun k =>
  Vertical.context n lam fun s a p x =>
    let b := Selection.boundary s p
    let f := Vertical.flagged s p x
    let l := rlabel n s a p x
    let m := lhs s p x
    let e := rhs n s a p x
    lam f fun z =>
      split z (lam f fun w => path (bin l (app m w) (app e w)) w)
        (lam b fun v => lam (Vertical.liftAt p x v) fun r => bin (bin (bin k s a) p x) v r)
def roundInputs (n : Nat) := arr (Vertical.reconstructType n) (roundType n)

theorem honestProofTyped : Every .empty (honestProof 0).read (honestType 0).read :=
  verified (t := honestProof 0) (a := honestType 0) 80 (by unfold derivable; decide +kernel)


theorem roundBodyTyped : Every .empty (roundBody 0).read (roundInputs 0).read :=
  verified (t := roundBody 0) (a := roundInputs 0) 80 (by unfold derivable; decide +kernel)

def roundProof := app (roundBody 0) Vertical.restored
theorem roundTyped : Every .empty roundProof.read (roundType 0).read :=
  roundBodyTyped.app Vertical.restoredTyped
end Segment
end RSTT.FlatParameters.Derivation
