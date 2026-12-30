import FlatParameters.Glue36BaseComparison

/-! At either endpoint the hypotheses on the whole family give a Segal and Rezk fiber. -/
namespace RSTT.FlatParameters.Derivation.Glue36.Open
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace Boundary
def r := free 3
def v := free 4
def y := free 5
def rez := Categories.pointRezk (base 3) (a 3)
def inner := Triangle.inner (base 4) (a 4)
def stage (Γ : Env) (n : Nat) := ((context Γ n).bind rez).bind inner
def fiberAt (Γ : Env) (n : Nat) := (stage Γ n).bind (x 5)
def line := Transport35.vertical x a y
def pair (j : Form) := Form.pair base y j
def ty (j : Form) := app line j
def phi (j : Form) := app a (pair j)
def seg (j : Form) := app (fun _ => Realization.inferAt (base 6) (v 6)) (pair j)
def complete (j : Form) := app r (pair j)
def apply2 (t : Expr) := Expr.bind .lam rez (.bind .lam inner t)

variable (Γ : Env) (n : Nat)

theorem rezTyped : Judges (context Γ n) rez (.univ (max n 0)) :=
  Display.sectionsTyped (baseSorted Γ n) (Categories.rezkTyped _) (aReady Γ n)
theorem innerTyped : Judges ((context Γ n).bind rez) inner (.univ (max (max 0 n) 0)) := by
  let Δ := (context Γ n).bind rez
  have t := (baseSorted Γ n).wk rez
  have a' : Judges (context Γ n) (a 3) ((base 3).fn (.univ 0)) := aReady Γ n
  have f := a'.wkFn rez
  have q : Judges (Δ.bind (Triangle.shape.fn (base 4))) (.var 0) (Triangle.shape.fn (base 5)) :=
    Judges.here
  have z := ((f.wkFn _).wkFn Triangle.shape).applyFn ((q.wkFn _).applyFn .here)
  exact .pi ((Triangle.shapeTyped Δ).fn t)
    ((Triangle.hornTestTyped _).applyFn (.lam (Triangle.shapeTyped _) z))

theorem raised {p q : Expr} (h : Judges (point Γ n) p q) :
    Judges (fiberAt Γ n) (rename (up Nat.succ) (rename (up Nat.succ) p))
      (rename (up Nat.succ) (rename (up Nat.succ) q)) := by
  have d : RenOK (context Γ n) ((context Γ n).bind rez) Nat.succ := RenOK.weak
  have k : RenOK ((context Γ n).bind rez) (stage Γ n) Nat.succ := RenOK.weak
  exact (h.ren (RenOK.under (μ:=.plain) d)).ren (RenOK.under (μ:=.plain) k)

theorem xTyped : Judges (stage Γ n) (x 5) (.univ n) :=
  ((xReady Γ n).wk rez).wk inner
theorem productTyped : Judges (fiberAt Γ n) (base 6) (.univ n) :=
  (((baseSorted Γ n).wk rez).wk inner).wk (x 5)
theorem familyTyped : Judges (fiberAt Γ n) (a 6) ((base 6).fn (.univ 0)) :=
  (((aReady Γ n).wk rez).wk inner).wk (x 5)
theorem locTyped : Judges (fiberAt Γ n) (line 6) LocalSelection.edge :=
  raised Γ n (curveReady Γ n)
theorem pointwiseRezk : Judges (fiberAt Γ n) (r 6) (Categories.pointRezk (base 6) (a 6)) :=
  ((Judges.here (Γ:=context Γ n) (a:=rez)).wk inner).wk (x 5)
theorem triangles : Judges (fiberAt Γ n) (v 6) (Triangle.inner (base 6) (a 6)) :=
  (Judges.here (Γ:=(context Γ n).bind rez) (a:=inner)).wk (x 5)
def bound (j : Bool) := if j then hi else lo
variable (j : Bool)
theorem endsTyped : Judges (fiberAt Γ n) (bound j 6) (I 6) := by
  cases j
  · exact .basic .lo
  · exact .basic .hi
theorem tipTyped : Judges (fiberAt Γ n) (pair (bound j) 6) (base 6) :=
  .pack (productTyped Γ n) .here (endsTyped Γ n j)
theorem segalReady : Judges (fiberAt Γ n) (seg (bound j) 6) (TT.segal (ty (bound j)) 6) := by
  have k := Realization.inferTyped (productTyped Γ n) (familyTyped Γ n) (triangles Γ n)
  have t := Display.sectionAt k (tipTyped Γ n j)
  have m := Triangle.segalTyped ((locTyped Γ n).app (endsTyped Γ n j))
  cases j <;> exact t.conv m ((conversion _ _ 100).get (by decide +kernel)).down
theorem rezkReady : Judges (fiberAt Γ n) (complete (bound j) 6) (TT.rezk (ty (bound j)) 6) := by
  have t := Display.sectionAt (pointwiseRezk Γ n) (tipTyped Γ n j)
  have m := (Stationary.completeTyped (fiberAt Γ n)).inst ((locTyped Γ n).app (endsTyped Γ n j))
  cases j <;> exact t.conv m ((conversion _ _ 100).get (by decide +kernel)).down

end Boundary

end RSTT.FlatParameters.Derivation.Glue36.Open
