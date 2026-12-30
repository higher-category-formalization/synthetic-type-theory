import FlatParameters.Glue36Stationary

/-! The actual split map at both endpoints of the interval. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

def atFiber (x a w z : Form) :=
  isEquiv (app a z) (app (bundle x a w) z) (app (glue x a w) z)
def endpoint (x a w u j : Form) := atFiber x a w (pair (product x I) u j)

namespace Open
def endPoint (j : Form) := pair base u j
def literal (j : Form) := endpoint x a w u j
def fromSplit (j : Form) := app (glue x a w) (endPoint j)

def equation (z : Expr) :=
  invertible (.two .app (a 4) z) (.two .app (target 4) z) (.two .app (glue x a w 4) z)
theorem literalReady (Γ : Env) (n : Nat) {j : Form} (hj : Judges (point Γ n) (j 4) (I 4)) :
    Judges (point Γ n) (equation (endPoint j 4)) (.univ 0) := by
  have k : Judges (point Γ n) (endPoint j 4) (base 4) :=
    .pack ((baseSorted Γ n).wk (x 3)) (uReady Γ n) hj
  have e := ((aReady Γ n).wk (x 3)).app k
  have r := ((targetReady Γ n).wk (x 3)).app k
  exact invertibleTyped e r (((mapTyped Γ n).wk (x 3)).app k)

theorem loBeta : Conv (raw lo 4) (literal lo 4) := by
  have z : Conv (app fiber lo 4) (fromSplit lo 4) :=
    .symm (.trans .beta (.trans .split (.two .beta (.refl _))))
  have y : Conv (image lo 4) (app target (endPoint lo) 4) :=
    ((conversion _ _ 55).get (by decide +kernel)).down
  exact GluingHorn.mapCongr (a:=lower 4) (a':=app a (endPoint lo) 4) .beta y z

theorem hiBeta : Conv (raw hi 4) (literal hi 4) := by
  have z : Conv (app fiber hi 4) (fromSplit hi 4) :=
    .symm (.trans .beta (.trans .split (.two .beta (.refl _))))
  have y : Conv (image hi 4) (app target (endPoint hi) 4) :=
    ((conversion _ _ 55).get (by decide +kernel)).down
  exact GluingHorn.mapCongr (a:=upper 4) (a':=app a (endPoint hi) 4) .beta y z

theorem atZero (Γ : Env) (n : Nat) : Judges (point Γ n) (atEnd false) (literal lo 4) :=
  (before Γ n).conv (literalReady Γ n (j:=lo) (.basic .lo)) loBeta
theorem atOne {Γ : Env} {n : Nat} {s r : Expr} (hs : Judges (point Γ n) s (topTest 4))
    (hr : Judges (point Γ n) r (complete 4)) :
    Judges (point Γ n) (.two .app (atEnd true) (contraction s r)) (literal hi 4) :=
  ((after Γ n).applyFn (unitTyped Γ n hs hr)).conv (literalReady Γ n (j:=hi) (.basic .hi)) hiBeta

end Open

end RSTT.FlatParameters.Derivation.Glue36
