import FlatParameters.ArrowReverse

/-! An equivalence induces equivalences of ordinary identity types by its actual path action. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Arrow
open Script Sorting

def apType (n : Nat) := square n piT fun a t f y x =>
  arr (eqv a t f) (eqv (path x y) (path (app f x) (app f y)) (act f x y))
def apBody (n : Nat) := lam (systemType n) fun m => lam (comparisonType n) fun h =>
  lam (turnType n) fun l => lam (Limits.conclusion n) fun c =>
  square n lam fun a t f y x => lam (eqv a t f) fun e =>
    let k := bin (bin (bin c (path y x) (path x y)) (path (app f x) (app f y)) (turn n a y x))
      (act f x y) (enc n a f y x)
    let t0 := app (bin l a y) x
    let w := bin (bin (bin m a (predicate a f y)) y (refl (app f y))) (app e (app f y)) x
    app (bin k t0 w) (app (bin (bin h a t) f y) x)
def apLast (n : Nat) := arr (turnType n) (arr (Limits.conclusion n) (apType n))
def apArgs (n : Nat) := arr (systemType n) (arr (comparisonType n) (apLast n))
theorem apBodyTyped : Every .empty (apBody 0).read (apArgs 0).read :=
  verified (t := apBody 0) (a := apArgs 0) 80 (by unfold derivable; decide +kernel)



def apStep := bin (apBody 0) systemProof (comparison 0)
theorem stepTyped : Every .empty apStep.read (apLast 0).read :=
  (apBodyTyped.app systemTyped).app comparisonTyped
def apOp := evaluate (shift 0 apStep.read) rev Limits.cancelOp
theorem apTyped (Γ : Env) : Judges Γ apOp (apType 0).read := by
  have k : Judges Γ (shift 0 apStep.read)
      ((turnType 0).read.fn ((Limits.conclusion 0).read.fn (apType 0).read)) :=
    stepTyped.closed 0 Γ
  exact (k.applyFn (revTyped Γ)).applyFn (Limits.cancelReady Γ)
end Arrow
end RSTT.FlatParameters.Derivation
