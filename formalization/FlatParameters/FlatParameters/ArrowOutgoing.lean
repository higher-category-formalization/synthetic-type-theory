import FlatParameters.ArrowTotal
import FlatParameters.ArrowAction
import FlatParameters.Postcompose

/-! Transport of the matching path in the outgoing arrow space. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Arrow
open Script Sorting

def atStart (i b a y : Script) := lam (arr i a) fun g => path y (app g b)
def outgoing (i b a y : Script) := total (arr i a) (atStart i b a y)
def onOutgoing (i b a t f y : Script) :=
  combined (arr i a) (arr i t) (post i a f) (atStart i b a y) (atStart i b t (app f y))
    (lam (arr i a) fun g => act f y (app g b))
def outType (n : Nat) := piT (U n) fun i => piT i fun b =>
  piT (U n) fun a => piT (U n) fun t => piT (arr a t) fun f =>
  piT a fun y => arr (eqv a t f)
    (eqv (outgoing i b a y) (outgoing i b t (app f y)) (onOutgoing i b a t f y))
def outBody (n : Nat) := lam (postType n) fun r => lam (apType n) fun m =>
  lam (combinedType n) fun c =>
  lam (U n) fun i => lam i fun b => lam (U n) fun a => lam (U n) fun t =>
  lam (arr a t) fun f => lam a fun y => lam (eqv a t f) fun e =>
    let l := bin (bin r i a) t (pair (equiv a t) f e)
    let k := lam (arr i a) fun g => act f y (app g b)
    let h := lam (arr i a) fun g => bin (bin (bin m a t) f (app g b)) y e
    let d := bin (bin (bin c (arr i a) (arr i t)) (post i a f) (atStart i b a y))
      (atStart i b t (app f y)) k
    bin d l h
def outInputs (n : Nat) := arr (postType n) (arr (apType n) (arr (combinedType n) (outType n)))
theorem outBodyTyped : Every .empty (outBody 0).read (outInputs 0).read :=
  verified (t := outBody 0) (a := outInputs 0) 80 (by unfold derivable; decide +kernel)


def outStep := app (outBody 0) postProof
def outOp := evaluate (shift 0 outStep.read) apOp combinedOp
theorem outTyped (Γ : Env) : Judges Γ outOp (outType 0).read := by
  have k : Judges Γ (shift 0 outStep.read) ((apType 0).read.fn
      ((combinedType 0).read.fn (outType 0).read)) :=
    (outBodyTyped.app postTyped).closed 0 Γ
  exact (k.applyFn (apTyped Γ)).applyFn (combinedTyped Γ)
end Arrow
end RSTT.FlatParameters.Derivation
