import FlatParameters.ConstantSection

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Constant
open Script Sorting Compose

open Segment
def preludeAt (n : Nat) (bind : Script → (Script → Script) → Script)
    (act : Script → Script → Script → Script → Script → Script → Script → Script →
      Script → Script → Script → Script → Script) :=
  bind (U n) fun a => bind (op a) fun m => bind (U n) fun Z => bind a fun b =>
  bind (lower a m b) fun l => bind (idem a m) fun d => bind (unique a m) fun k =>
  bind a fun e => bind (upper a m e) fun h => bind (U n) fun c =>
  bind (arr a c) fun j => bind (arr a Z) (act a m Z b l d k e h c j)
def action (a m Z b l d k s : Script) :=
  Inverses.traces a (fiberT (arr a Z) (evalSource a Z b) (app s b)) (mark a m Z b l d k (app s b))
def matching (n : Nat) (a m Z b l d k e s r : Script) :=
  let x := app s b
  good a b e (reading a Z b x) r (source a m Z b l d k x)
    (target n a m Z b l d k x) (element a m Z b l d k s)
def required (n : Nat) (a m Z b l d k e h s r : Script) :=
  request n a (triangle a m) (topFace a m e h) (Constant.diag a m d)
    (arr a Z) Z (evalSource a Z b) (flatTriangle a m Z)
    (Constant.restriction a m Z b l d k) (app s b) r
def select (a m Z b l d k s : Script) :=
  Selection.localAt (arr a Z) (evalSource a Z b) (flatTriangle a m Z)
    (Constant.restriction a m Z b l d k) s
def test (a m Z b l d e h c j : Script) :=
  Inverses.diagrams a (triangle a m) c (face a m b l) (topFace a m e h) (Constant.diag a m d) j Z

def arrow (n : Nat) (a m Z b l d k s : Script) :=
  fst (app (target n a m Z b l d k (app s b)) (element a m Z b l d k s))

def useType (n : Nat) := preludeAt n piT fun a m Z b l d k e h c j s =>
  piT (action a m Z b l d k s) fun r => arr (test a m Z b l d e h c j)
    (arr (required n a m Z b l d k e h s r)
    (arr (matching n a m Z b l d k e s r) (arr (select a m Z b l d k (arrow n a m Z b l d k s)) (stationary a (arrow n a m Z b l d k s)))))
def useBody (n : Nat) := lam (criterionType n) fun H => lam (rules n) fun P =>
  preludeAt n lam fun a m Z b l d k e h c j s =>
    lam (action a m Z b l d k s) fun r => lam (test a m Z b l d e h c j) fun D =>
    lam (required n a m Z b l d k e h s r) fun v =>
      let x := app s b
      let p := bin (bin (bin (bin P a m) Z b) l d) k x
      let α := bin (bin (bin (bin H a (triangle a m)) c (face a m b l))
        (topFace a m e h) (Constant.diag a m d)) j Z
      let β := bin (bin (bin α D b) e (evalSource a Z b)) (flatTriangle a m Z)
        (Constant.restriction a m Z b l d k)
      bin (bin (bin β x r) v (triangleAt a m Z b l d k x)) p (element a m Z b l d k s)
def useInputs (n : Nat) := arr (criterionType n) (arr (rules n) (useType n))
theorem useBodyTyped : Every .empty (useBody 0).read (useInputs 0).read :=
  verified (t := useBody 0) (a := useInputs 0) 80 (by unfold derivable; decide +kernel)

def constancy := bin (useBody 0) criterion (observations 0)
theorem constancyTyped : Every .empty constancy.read (useType 0).read :=
  (useBodyTyped.app criterionTyped).app observationsTyped
end Constant
end RSTT.FlatParameters.Derivation
