import FlatParameters.Glue36Climb
import FlatParameters.Glue36Endpoints

/-! Compare the initial meet line with the constant line at zero. -/
namespace RSTT.FlatParameters.Derivation.Glue36.Open
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace Bottom
def options (k : Disjunction.Binder)
    (f : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k i fun e => k (Relative.Lattice.op i) fun m =>
  k (Relative.Lattice.comm i m) fun c => k (Horn.lowerBound i b m) fun l =>
  k (Horn.upperBound i e m) fun r => k (Relative.isSet i) fun s =>
  k (arr i (U 0)) fun a => k (moves i b e a) (f i b e m c l r s a)
def rule := options all fun i b e m c v t _ a w => all (app a b) fun z =>
    eq (two w (const i b) z) (two (rise i b e m c v t a w) b z)
def proof := lam compares fun h => options lam fun i b e m c v t s a w =>
  lam (app a b) fun z =>
    let l := six h i b e s a w
    let r := six l b b (const i b) (refl b) (refl b) z
    four r (segment i m b) v (meetStart i b m c v b) (app t b)
theorem checked : Every .empty (proof 0) (arr compares rule 0) :=
  validate (by unfold accepts; decide +kernel)
def op := Expr.two .app (proof 0) compareOp
theorem ready : Every .empty op (rule 0) := checked.app compareReady

def applied :=
  evaluate (evaluate (evaluate (evaluate op (I 0) (lo 0)) (hi 0) (.basic .meet))
    (.basic .meetComm) (.basic .botLe)) (.basic .leTop) (.basic .intervalSet)
def law := moveAt fun y v => compatible lo y (app v (const I lo)) (partialMove y v)
theorem typed (Γ : Env) : Judges Γ applied (law 0) := by
  have k : Judges Γ op (rule 0) := ready.closed 0 Γ
  have l := (((k.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app (.basic .meet)
  exact (((l.app (.basic .meetComm)).app (.basic .botLe)).app (.basic .leTop)).app (.basic .intervalSet)
def ascend := climb x a w u
def comparison := evaluate applied (curve 4) (maps 4)
theorem comparisonTyped (Γ : Env) (n : Nat) : Judges (point Γ n) comparison
    (compatible lo curve (app maps (const I lo)) ascend 4) :=
  ((typed (point Γ n)).app (curveReady Γ n)).app (movesReady Γ n)

end Bottom

end RSTT.FlatParameters.Derivation.Glue36.Open
