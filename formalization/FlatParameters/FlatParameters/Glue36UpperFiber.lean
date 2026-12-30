import FlatParameters.Glue36Fixed

/-! The Rezk and inner hypotheses supply the two stationary tests at
the upper endpoint of each vertical line. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap rows arrow slice)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 34000
set_option maxHeartbeats 6500000
set_option pp.maxSteps 650

namespace Open
namespace Through

def rez := Categories.pointRezk (base 3) (a 3)
def inner := Triangle.inner (base 3) (a 3)
def marks := prescribed 3
def extra (Γ : Env) (n : Nat) :=
  (((context Γ n).bind rez).bind (inner.wk 0)).bind ((marks.wk 0).wk 0)
def index (Γ : Env) (n : Nat) := (extra Γ n).bind (x 6)
def basePoint := free 6
def atTop := pair base basePoint hi
def A := app a atTop
def E := app (Transport35.vertical x a basePoint) hi
def localAt := Passage.target I hi P (Transport35.vertical x a basePoint)
def atShifts := all (arr I I) (Passage.marked I hi P
  (Transport35.vertical x a basePoint) (shift x a w basePoint))
def conclusion := Passage.compare I lo (Transport35.vertical x a basePoint)
  (app α basePoint) (shift x a w basePoint) (climb x a w basePoint)
def put (t : Expr) := rename (up Nat.succ) (rename (up Nat.succ) (rename (up Nat.succ) t))
def sg := Triangle.atConstant (.var 2) (atTop 7)
def rz := Expr.two .app (.var 3) (atTop 7)
variable (Γ : Env) (n : Nat)
theorem samePoint {t b : Expr} (h : Judges (point Γ n) t b) :
    Judges (index Γ n) (put t) (put b) := by
  have i := h.ren (RenOK.under (μ:=.plain) (b:=x 3)
    (RenOK.weak (Γ:=context Γ n) (μ:=.plain) (b:=rez)))
  have j := i.ren (RenOK.under (μ:=.plain) (b:=x 4)
    (RenOK.weak (μ:=.plain) (b:=inner.wk 0)))
  exact j.ren (RenOK.under (μ:=.plain) (b:=x 5)
    (RenOK.weak (μ:=.plain) (b:=(marks.wk 0).wk 0)))

theorem current : Judges (index Γ n) (E 7) (.univ 0) :=
  samePoint Γ n (topReady Γ n)
theorem atTip : Judges (index Γ n) (atTop 7) (base 7) :=
  .pack (((((baseSorted Γ n).wk _).wk _).wk _).wk _) .here (.basic .hi)
theorem familyRezkSort : Judges (context Γ n) rez (.univ (max n 0)) :=
  Display.sectionsTyped (baseSorted Γ n) (Categories.rezkTyped _) (aReady Γ n)
theorem innerSort : Judges (context Γ n) inner (.univ (max (max 0 n) 0)) := by
  have f : Judges (context Γ n) (a 3) ((base 3).fn (.univ 0)) := aReady Γ n
  have t := Triangle.shapeTyped (context Γ n)
  let d := Triangle.shape.fn (base 3)
  have j : Judges ((context Γ n).bind d) (.var 0) (Triangle.shape.fn (base 4)) := .here
  have y := ((f.wkFn _).wkFn Triangle.shape).applyFn ((j.wkFn _).applyFn .here)
  exact .pi (t.fn (baseSorted Γ n)) ((Triangle.hornTestTyped _).applyFn (.lam (Triangle.shapeTyped _) y))

theorem segal : Judges (index Γ n) sg (TT.segal E 7) := by
  have m : Judges (index Γ n) (.var 2) (Triangle.inner (base 7) (a 7)) :=
    ((Judges.here (Γ:=(context Γ n).bind rez) (a:=inner.wk 0)).wk _).wk _
  have f : Judges (index Γ n) (a 7) ((base 7).fn (.univ 0)) :=
    ((((aReady Γ n).wk _).wk _).wk _).wk _
  have d := Triangle.fiberSegal f m (atTip Γ n)
  have c : Conv (A 7) (E 7) := .symm .beta
  have e := convSub (s:=replaceAt 0 (A 7)) (t:=replaceAt 0 (E 7))
    (by intro i; cases i with
        | zero => exact c
        | succ i => exact .refl _) (Horn.segalType (.var 0))
  exact d.conv (Triangle.segalTyped (current Γ n)) e
theorem completeAt : Judges (index Γ n) rz (TT.rezk E 7) := by
  have h : Judges (index Γ n) (.var 3) (Categories.pointRezk (base 7) (a 7)) :=
    (((Judges.here (Γ:=context Γ n) (a:=rez)).wk _).wk _).wk _
  have y := Display.sectionAt h (atTip Γ n)
  have c : Conv (A 7) (E 7) := .symm .beta
  exact y.conv ((Stationary.completeTyped (index Γ n)).inst (current Γ n))
    (.trans (.two (.refl _) c) .beta)

end Through
end Open
end RSTT.FlatParameters.Derivation.Glue36
