import FlatParameters.HornSpan
import FlatParameters.HornShort

namespace RSTT.FlatParameters.TransportHorn
open TT TT.Form Derivation LocalSelection TransportFactor
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

def factorization (a : Form) :=
  Form.sum (arr (TT.dsections a) (marked a)) fun r =>
  Form.prod (isEquiv (TT.dsections a) (marked a) r)
    (all (flagged a) fun z => eq (app r (app (projection a) z)) (app (read a) z))
def criterion (a : Form) := arr (equivalence a) (arr (tested a) (factorization a))
def compare := Expr.two .app (evaluate (evaluate HornSpan.solve
  (flagged A 1) (LocalSelection.sections 1)) (marked A 1) (projection A 1)) (read A 1)

theorem compareTyped (Γ : Env) : Judges (Γ.bind edge) compare (criterion A 1) := by
  have k := ((HornSpan.solveTyped _).app (flagTyped Γ)).app (sectionsTyped Γ)
  exact ((k.app (seenTyped Γ)).app (diagTyped Γ)).app (readTyped Γ)

end RSTT.FlatParameters.TransportHorn
