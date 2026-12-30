import FlatParameters.Glue36Projection

/-! Equivalences at both endpoints before reducing the split on the base. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace Ends
def use (r : Bool) (t : Form) :=
  Expr.two .app (evaluate (evaluate (t 0) postOp (I 0)) (lo 0) (hi 0)) (result r)
theorem initialTyped (Γ : Env) : Judges Γ (use false initialBody) (initialRule I lo hi 0) := by
  have h : Judges Γ (initialBody 0) (inputs false initialRule 0) := initialChecked.closed 0 Γ
  have k := ((h.app (postTyped Γ)).app (.basic .interval)).app (.basic .lo)
  exact (k.app (.basic .hi)).app (projectionTyped Γ false)
theorem finalTyped (Γ : Env) : Judges Γ (use true finalBody) (finalRule I lo hi 0) := by
  have h : Judges Γ (finalBody 0) (inputs true finalRule 0) := finalChecked.closed 0 Γ
  have k := ((h.app (postTyped Γ)).app (.basic .interval)).app (.basic .lo)
  exact (k.app (.basic .hi)).app (projectionTyped Γ true)
end Ends

namespace Open
def atEnd (r : Bool) := evaluate (evaluate
  (if r then Ends.use true Ends.finalBody else Ends.use false Ends.initialBody)
  (curve 4) (introLine 4)) (step 4) (accord 4)
def image (j : Form) := Ends.target lo hi curve introLine j
def raw (j : Form) := isEquiv (app curve j) (image j) (app fiber j)
def unit := Ends.stationary hi curve step
variable (Γ : Env) (n : Nat)
theorem before : Judges (point Γ n) (atEnd false) (raw lo 4) := by
  have e := ((Ends.initialTyped (point Γ n)).app (curveReady Γ n)).app (mapReady Γ n)
  exact (e.app (shiftReady Γ n)).app (accordReady Γ n)
theorem after : Judges (point Γ n) (atEnd true) (arr unit (raw hi) 4) := by
  have e := ((Ends.finalTyped (point Γ n)).app (curveReady Γ n)).app (mapReady Γ n)
  exact (e.app (shiftReady Γ n)).app (accordReady Γ n)

end Open

end RSTT.FlatParameters.Derivation.Glue36
