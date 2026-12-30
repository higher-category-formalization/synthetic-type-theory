import FlatParameters.ProbeInputs

namespace RSTT.FlatParameters.Derivation.Promotion.Squares.Testing
open TT TT.Form TT.Induction Disjunction Horn Geometry Computation
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def detected (d : Form) :=
  all (arr I (pathSystem I meet d)) fun k =>
    arr (Vertices.V k lo lo) (arr (Vertices.V k hi lo) (arr (Vertices.V k hi hi)
      (eq (app k lo) (app k hi))))
def applyTests := evaluate
  (evaluate (evaluate Vertices.detect (Y 6) (witness .whole))
    (witness .bottomFirst) (witness .bottomSecond))
  (witness .rightFirst) (witness .rightSecond)

theorem applyTestsTyped (Γ : Env) (n : Nat) :
    Judges (context Γ n) applyTests (detected Y 6) := by
  have k := (Vertices.detectTyped (context Γ n)).app (yTyped Γ n)
  have u := (k.app (witnessTyped Γ n .whole)).app (witnessTyped Γ n .bottomFirst)
  have v := (u.app (witnessTyped Γ n .bottomSecond)).app (witnessTyped Γ n .rightFirst)
  exact v.app (witnessTyped Γ n .rightSecond)
theorem vertices (Γ : Env) (n : Nat) :
    Judges Γ (bindInputs n applyTests) (atSquares n (detected Y 6)) :=
  underInputs (applyTestsTyped Γ n)

end RSTT.FlatParameters.Derivation.Promotion.Squares.Testing
