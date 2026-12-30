import FlatParameters.MarkedDisplay
import FlatParameters.MarkedProjection

/-! Transport an arbitrary predicate of small families along a
pointwise type equality. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (arrow rows)
set_option maxRecDepth 24000
set_option maxHeartbeats 4600000

def predicate (t : Form) := arr (arrow t) (U 0)
def transfer (t r : Form) := all (arrow t) fun d => all (arrow t) fun e =>
  arr (Relative.links t d e) (arr (app r d) (app r e))
def move := all (U 0) fun t => all (predicate t) (transfer t)
def moveBody := lam Distribute.promote fun ext => lam (U 0) fun t =>
  lam (predicate t) fun r => lam (arrow t) fun d => lam (arrow t) fun e =>
  lam (Relative.links t d e) fun u => lam (app r d) fun v =>
    carry 0 (arrow t) r d v e (five ext t (const t (U 0)) d e u)
theorem moveChecked : Every .empty (moveBody 0) (arr Distribute.promote move 0) :=
  validate (by unfold accepts; decide +kernel)

def moveOp := Expr.two .app (moveBody 0) GlobalChoice.enlarge
theorem moveTyped (Γ : Env) : Judges Γ moveOp (move 0) := by
  have h : Judges Γ (moveBody 0) (arr Distribute.promote move 0) := moveChecked.closed 0 Γ
  exact h.app (GlobalChoice.enlargeTyped Γ)

end RSTT.FlatParameters.Derivation.MarkedRows
