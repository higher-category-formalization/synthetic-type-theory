import FlatParameters.FactorCompose

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace HornSpan
open Script Sorting Selection

def commutes (v p q r : Script) := piT v fun w => path (app r (app p w)) (app q w)
def matchSides (v s t p q : Script) := sig (arr s t) fun r =>
  prod (eqv s t r) (commutes v p q r)

def span (n : Nat) (b : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script) :=
  b (U n) fun v => b (U n) fun s => b (U n) fun t =>
    b (arr v s) fun p => b (arr v t) (k v s t p)
def spanType (n : Nat) := span n piT fun v s t p q =>
  arr (eqv v s p) (arr (eqv v t q) (matchSides v s t p q))
def build (n : Nat) := lam (Limits.conclusion n) fun cancel =>
  span n lam fun v s t p q => lam (eqv v s p) fun e => lam (eqv v t q) fun d =>
    let r := lam s fun u => app q (Limits.inverse e u)
    let h := lam v fun w => ap q (Limits.unit v p e w)
    let k := app (bin (bin (bin (bin cancel v s) t p) r q) e d) h
    pair (matchSides v s t p q) r (pair (prod (eqv s t r) (commutes v p q r)) k h)
def buildArgs (n : Nat) := arr (Limits.conclusion n) (spanType n)
theorem buildTyped : Every .empty (build 0).read (buildArgs 0).read :=
  verified (t := build 0) (a := buildArgs 0) 80 (by unfold derivable; decide +kernel)



def solve := Expr.two .app (shift 0 (build 0).read) Limits.cancelOp
theorem solveTyped (Γ : Env) : Judges Γ solve (spanType 0).read := by
  have k : Judges Γ (shift 0 (build 0).read) ((Limits.conclusion 0).read.fn (spanType 0).read) :=
    buildTyped.closed 0 Γ
  exact k.applyFn (Limits.cancelReady Γ)
end HornSpan
end RSTT.FlatParameters.Derivation
