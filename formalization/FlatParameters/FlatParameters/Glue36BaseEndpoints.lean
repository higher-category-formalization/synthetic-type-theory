import FlatParameters.Glue36BaseConditional

/-! Both axes of the actual gluing map are equivalences under the ambient hypotheses. -/
namespace RSTT.FlatParameters.Derivation.Glue36.Open
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

def F := glue x a w
def alongZero := Expr.bind .lam (x 3) (atEnd false)
def alongOne := Boundary.apply2 (.bind .lam (x 5)
  (.two .app (Boundary.lift (atEnd true)) (Boundary.contraction true)))
def axis (r : Bool) := A4.axis (x 3) (a 3) (target 3) (F 3) r
theorem alongZeroTyped (Γ : Env) (n : Nat) : Judges (context Γ n) alongZero (axis false) :=
  .lam (xReady Γ n) (atZero Γ n)
theorem alongOneTyped (Γ : Env) (n : Nat) : Judges (context Γ n) alongOne
    (Boundary.rez.fn ((Triangle.inner (base 3) (a 3)).fn (axis true))) := by
  let d := endpoint x a w Boundary.y hi
  have t : Judges (Boundary.fiberAt Γ n) (Boundary.lift (atEnd true))
      ((Boundary.result true 6).fn (d 6)) := Boundary.raised Γ n (oneConditional Γ n)
  have r := t.applyFn (Boundary.unitTyped Γ n true)
  exact .lam (Boundary.rezTyped Γ n) (.lam (Boundary.innerTyped Γ n)
    (.lam (Boundary.xTyped Γ n) r))
end RSTT.FlatParameters.Derivation.Glue36.Open
