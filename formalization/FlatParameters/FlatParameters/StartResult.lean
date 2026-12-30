import FlatParameters.StartNatural
import FlatParameters.StartGate

namespace RSTT.FlatParameters.TransportStart.Action
open TT TT.Form Derivation LocalSelection
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

def through := invertible u b (after u q f)
def args := evaluate (evaluate (evaluate (shift 0 (Factor.Start.applyGate 0).read) s t) sf tf)
  atZero through
def operation := Expr.two .app (evaluate (evaluate args onArrow left) right product) eliminate

theorem operationTyped (Γ : Env) :
    Judges (context Γ) operation (s.fn (t.fn (atZero.fn onArrow))) := by
  have l := invertibleTyped (uTyped Γ) (aTyped Γ) (pTyped Γ)
  have r := invertibleTyped (vTyped Γ) (bTyped Γ) (qTyped Γ)
  have d := invertibleTyped (aTyped Γ) (bTyped Γ) (gTyped Γ)
  have e := invertibleTyped (uTyped Γ) (bTyped Γ) (Judges.after (uTyped Γ) (qTyped Γ) (fTyped Γ))
  have w := invertibleTyped (uTyped Γ) (vTyped Γ) (fTyped Γ)
  have k := ((Factor.Start.applyGateTyped.closed 0 _).app (sTyped Γ)).app (tTyped Γ)
  have j := (((((k.app l).app r).app d).app e).app w)
  exact (((j.app (leftTyped Γ)).app (rightTyped Γ)).app (compositeTyped Γ)).app (eliminateTyped Γ)

def conclusion := all (pow (U 0)) fun a => all (pow (U 0)) fun b =>
  all (transformation a b) fun α => all (preserves a b α) fun h =>
    arr (assumptions a) (arr (assumptions b)
      (arr (isEquiv (app a lo) (app b lo) (app α lo))
        (isEquiv (selected a) (selected b) (onMarked a b α h))))
def result := Expr.bind .lam edge (.bind .lam edge
  (.bind .lam transformations (.bind .lam preservation operation)))
theorem resultTyped (Γ : Env) : Judges Γ result (conclusion 0) :=
  .lam (edgeTyped Γ) (.lam (edgeTyped _) (.lam (transTyped Γ)
    (.lam (presTyped Γ) (operationTyped Γ))))

end RSTT.FlatParameters.TransportStart.Action
