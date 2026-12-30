import FlatParameters.PromotionFamilies

namespace RSTT.FlatParameters.Derivation.Promotion.Squares
open TT TT.Form TT.Induction Disjunction Horn Geometry Computation
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

variable (Γ : Env) (n : Nat)

def lineAt (j l : Form) := lam I fun i => two Q (app l i) j
def selected := lam I fun j => lam (arr I I) fun l => app W (lineAt j l)
def point := two Q (free 6) (free 6)
def coordinate := app A point
def atLine := lineAt (free 6) (free 7)

theorem yTyped : Judges (context Γ n) (Y 6) Input.d := by
  have g := ((atPlane Γ n).wk (I 0)).wk (I 0)
  have t := ((atFamily Γ n).wkFn (I 0)).wkFn (I 0)
  exact .lam (.basic .interval) (.lam (.basic .interval)
    (t.applyFn ((g.app (Judges.here.wk (I 0))).app .here)))
theorem location : Judges ((context Γ n).bind (I 0)) (point 7) (X 7) :=
  (((atPlane Γ n).wk (I 0)).app .here).app .here
def diagSeg := lam I fun i => fun k => Triangle.atConstant (V k) (two Q i i k)
def diagR := lam I fun i => app R (two Q i i)

theorem segalBeta : Conv (Horn.segalType (coordinate 7)) (TT.segal (atDiag Y (free 6)) 7) := by
  have c : Conv (coordinate 7) (atDiag Y (free 6) 7) :=
    .symm (.trans (.two .beta (.refl _)) .beta)
  have v := convSub (s:=replaceAt 0 (coordinate 7)) (t:=replaceAt 0 (atDiag Y (free 6) 7))
    (by intro i; cases i with
        | zero => exact c
        | succ i => exact .refl _) (Horn.segalType (.var 0))
  exact v

theorem rezkBeta : Conv (.two .app Categories.rezk (coordinate 7))
    (TT.rezk (atDiag Y (free 6)) 7) := by
  have c : Conv (coordinate 7) (atDiag Y (free 6) 7) :=
    .symm (.trans (.two .beta (.refl _)) .beta)
  exact .trans (.two (.refl _) c) .beta

theorem segTyped : Judges (context Γ n) (diagSeg 6) (segals Y 6) := by
  let Δ := context Γ n
  have h := Triangle.fiberSegal ((atFamily Γ n).wkFn (I 0))
    (Realization.wkInner (atInner Γ n) (I 0)) (location Γ n)
  have a := Triangle.segalTyped ((((yTyped Γ n).wk (I 0)).app .here).app .here)
  exact .lam (.basic .interval) (h.conv a segalBeta)

theorem rTyped : Judges (context Γ n) (diagR 6) (rezks Y 6) := by
  let Δ := (context Γ n).bind (I 0)
  have h := Display.sectionAt (Display.sectionWk (atComplete Γ n) (I 0)) (location Γ n)
  have a := (Stationary.completeTyped Δ).inst ((((yTyped Γ n).wk (I 0)).app .here).app .here)
  exact .lam (.basic .interval) (h.conv a rezkBeta)

end RSTT.FlatParameters.Derivation.Promotion.Squares
