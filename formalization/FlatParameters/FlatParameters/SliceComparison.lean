import FlatParameters.SliceFixed

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Slice
open Script Sorting Selection

open Promotion.FixedSide
def src (s p t r f : Script) :=
  let b := boundary s p
  Vertical.along t b r (decorate b f)
def res (s p t r f : Script) :=
  let b := boundary s p
  Vertical.project t b r (decorate b f)
def test (n : Nat) (s a p t r f : Script) :=
  let j := res s p t r f
  let x := src s p t r f
  eqv x (aim s p f) (Factor.twice x j (front n s a p f))
def rule (n : Nat) (op : Script → Script → Script) :=
  parameters n piT fun s a p t r =>
    piT s fun f => op (localAt s p t r f) (test n s a p t r f)

def forward (n : Nat) := lam (fixedType n) fun l => lam (frontType n) fun m =>
  lam (Factor.composeType n) fun c =>
  parameters n lam fun s a p t r =>
    lam s fun f => lam (localAt s p t r f) fun h =>
      let w := bin (bin c (src s p t r f) (fixedB s p f)) (aim s p f) (res s p t r f)
      let e := app (bin (bin (bin l s a) p t) r f) h
      app (bin w (front n s a p f) e) (bin (bin m s a) p f)
def backward (n : Nat) := lam (backType n) fun l => lam (frontType n) fun m =>
  lam (Factor.Start.dropType n) fun c =>
  parameters n lam fun s a p t r =>
    lam s fun f => lam (test n s a p t r f) fun h =>
      let w := bin (bin c (src s p t r f) (fixedB s p f)) (aim s p f) (res s p t r f)
      let d := app (bin w (front n s a p f) (bin (bin m s a) p f)) h
      app (bin (bin (bin l s a) p t) r f) d
def opposite (x y : Script) := arr y x
def forth (n : Nat) := arr (frontType n) (arr (Factor.composeType n) (rule n arr))
def back (n : Nat) := arr (frontType n) (arr (Factor.Start.dropType n) (rule n opposite))
def fwArgs (n : Nat) := arr (fixedType n) (forth n)
def bwArgs (n : Nat) := arr (backType n) (back n)
theorem forwardTyped : Every .empty (forward 0).read (fwArgs 0).read :=
  verified (t := forward 0) (a := fwArgs 0) 80 (by unfold derivable; decide +kernel)

theorem backwardTyped : Every .empty (backward 0).read (bwArgs 0).read :=
  verified (t := backward 0) (a := bwArgs 0) 80 (by unfold derivable; decide +kernel)



def projectFw := app (forward 0) introOp
def projectBw := app (backward 0) elimOp
theorem fwTyped : Every .empty projectFw.read (forth 0).read := forwardTyped.app introTyped
theorem bwTyped : Every .empty projectBw.read (back 0).read := backwardTyped.app elimTyped
def toFront := evaluate (shift 0 projectFw.read) projection Factor.composite
def ofFront := evaluate (shift 0 projectBw.read) projection Factor.Start.drop
theorem toFrontTyped (Γ : Env) : Judges Γ toFront (rule 0 arr).read := by
  have k : Judges Γ (shift 0 projectFw.read)
      ((frontType 0).read.fn ((Factor.composeType 0).read.fn (rule 0 arr).read)) := fwTyped.closed 0 Γ
  exact (k.applyFn (projectionTyped Γ)).applyFn (Factor.compositeTyped Γ)
theorem ofFrontTyped (Γ : Env) : Judges Γ ofFront (rule 0 opposite).read := by
  have k : Judges Γ (shift 0 projectBw.read)
      ((frontType 0).read.fn ((Factor.Start.dropType 0).read.fn (rule 0 opposite).read)) := bwTyped.closed 0 Γ
  exact (k.applyFn (projectionTyped Γ)).applyFn (Factor.Start.dropTyped Γ)
end Slice
end RSTT.FlatParameters.Derivation
