import FlatParameters.RelativeGluePathsRecognition

/-! Restriction on pointwise homotopies of dependent sections is itself an equivalence. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace RelativeGluing
open Script Sorting
open Limits (rows edge restrict conclusion cancelOp cancelReady)
open PathRestriction (params evalP cls recognitionType commuteType recognition
  recognitionTyped)

def pathType (n : Nat) := params n piT fun a b j t _ =>
  let x := rows b t
  piT x fun f => piT x fun g => eqv (hom b f g) (edge a j f g) (restrict a b j f g)

def pathBody (n : Nat) := lam (conclusion n) fun c => lam (strongType n) fun h =>
  lam (recognitionType n) fun r => lam (commuteType n) fun s =>
  params n lam fun a b j t e =>
    let x := rows b t
    lam x fun f => lam x fun g =>
      let before := evalP n b t f g
      let after := cls n a b j t f g
      let k := bin (bin (bin c (path f g) (hom b f g)) (edge a j f g) before)
        (restrict a b j f g) after
      let full := bin (bin h b t) f g
      let run := fun op => app (bin (bin (bin op a b) j t) e f) g
      app (bin k full (run r)) (run s)
def pathInputs (n : Nat) := arr (conclusion n) (arr (strongType n) (arr (recognitionType n)
  (arr (commuteType n) (pathType n))))
theorem pathBodyTyped : Every .empty (pathBody 0).read (pathInputs 0).read :=
  verified (t := pathBody 0) (a := pathInputs 0) 80 (by unfold derivable; decide +kernel)

def onPaths := evaluate (evaluate (shift 0 (pathBody 0).read) cancelOp (shift 0 strongProof.read))
    (shift 0 recognition) (shift 0 (PathRestriction.square 0).read)
theorem pathsTyped (Γ : Env) : Judges Γ onPaths (pathType 0).read := by
  have k : Judges Γ (shift 0 (pathBody 0).read)
      ((conclusion 0).read.fn ((strongType 0).read.fn ((recognitionType 0).read.fn
        ((commuteType 0).read.fn (pathType 0).read)))) := pathBodyTyped.closed 0 Γ
  have l := (k.applyFn (cancelReady Γ)).applyFn (happlyEquivalence Γ 0)
  exact (l.applyFn (recognitionTyped.closed 0 Γ)).applyFn (PathRestriction.squareTyped.closed 0 Γ)
end RelativeGluing
end RSTT.FlatParameters.Derivation
