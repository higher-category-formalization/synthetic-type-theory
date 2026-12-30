import FlatParameters.Glue36BaseStationary

/-! The two normalizations agree with stationary transport at their respective fixed endpoints. -/
namespace RSTT.FlatParameters.Derivation.Glue36.Open
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace Boundary
def lift (t : Expr) := rename (up Nat.succ) (rename (up Nat.succ) t)
def through (j : Bool) := if j then shift x a w y else climb x a w y
def motion (j : Bool) := app (through j) (bound j)
def move (j : Bool) := app (forward x a w y) (fixed j)
def proof (j : Bool) := lift (if j then pathAtTop 4 else Bottom.comparison)
def result (j : Bool) := all (height j) fun z => eq (app (motion j) z) z
variable (Γ : Env) (n : Nat) (j : Bool)
theorem motionTyped : Judges (fiberAt Γ n) (motion j 6) (arr (height j) (height j) 6) := by
  cases j
  · exact raised Γ n ((climbTyped Γ n).app (.basic .lo))
  · exact raised Γ n ((shiftReady Γ n).app (.basic .hi))
theorem pathTyped : Judges (fiberAt Γ n) (proof j)
    (compatible (bound j) line (move j) (through j) 6) := by
  cases j
  · exact raised Γ n (Bottom.comparisonTyped Γ n)
  · exact raised Γ n (atTopPath Γ n)

def z := free 6
def center (j : Bool) := app (fst (app (choice j) z)) hi
def shifted (j : Bool) := app (motion j) z
def compare (j : Bool) := app (move j) z
def contraction (j : Bool) :=
  Expr.bind .lam (height j 6)
    (concat 0 (height j 7) (shifted j 7) (center j 7) (z 7)
      (reverse 0 (height j 7) (center j 7) (shifted j 7) (.two .app ((proof j).wk 0) (.var 0)))
      (evaluate ((station j).wk 0) (.var 0) (hi 0)))
theorem unitTyped : Judges (fiberAt Γ n) (contraction j) (result j 6) := by
  let Δ := (fiberAt Γ n).bind (height j 6)
  have zt : Judges Δ (z 7) (height j 7) := by cases j <;> exact .here
  have a : Judges Δ (height j 7) (.univ 0) := by
    have t := (heightTyped Γ n j).wk (height j 6)
    cases j <;> exact t
  have y : Judges Δ (z 7) (app (fixedTarget j) lo 7) := by
    cases j <;> exact zt.conv ((Judges.lam (Judges.basic .interval) (a.wk (I 7))).app (.basic .lo)) (.symm .beta)
  have v : Judges Δ (center j 7) (height j 7) := by
    have k := (choiceTyped Γ n j).wk (height j 6)
    cases j <;> exact ((k.app y).fst.app (.basic .hi)).conv a .beta
  have d : Judges Δ (shifted j 7) (height j 7) := by
    have k := (motionTyped Γ n j).wk (height j 6)
    cases j <;> exact k.app zt
  have p : Conv (compare j 7) (center j 7) := by
    cases j <;> exact ((conversion _ _ 45).get (by decide +kernel)).down
  have e := (pathTyped Γ n j).wk (height j 6)
  have l := (stationary Γ n j).wk (height j 6)
  have start := heightTyped Γ n j
  cases j <;> exact .lam start
    (Judges.concat a d v zt (Judges.reverse a v d ((e.app zt).conv (.ident a v d)
      (.two p (.refl _)))) ((l.app zt).app (.basic .hi)))
end Boundary

end RSTT.FlatParameters.Derivation.Glue36.Open
