import FlatParameters.PromotionSquareTests
import FlatParameters.PromotionReduction

namespace RSTT.FlatParameters.Derivation.Promotion.Squares
open TT TT.Form TT.Induction Disjunction Horn Geometry Computation
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def pairStage (Γ : Env) (n : Nat) := ((context Γ n).bind (I 0)).bind (I 0)
def i := free 6
def j := free 7
def yAt := two Y i j
def rowData := two selected j (constLine I i)
def atPair := horizontal Y j (constLine I i)
def constantRow := constLine I yAt
def image := two Q i j
def rawFiber := app A image

theorem lineBeta : Conv (TT.hasLocal atPair 8) (TT.hasLocal constantRow 8) := by
  have c : Conv (atPair 8) (constantRow 8) :=
    .bind (.refl _) (.two (.two (.refl _) .beta) (.refl _))
  exact convSub (s:=replaceAt 0 (atPair 8)) (t:=replaceAt 0 (constantRow 8))
    (by intro k; cases k with
        | zero => exact c
        | succ _ => exact .refl _) (TT.hasLocal (free 0) 1)

theorem rawBeta : Conv (rawFiber 8) (yAt 8) :=
  .symm (.trans (.two .beta (.refl _)) .beta)
theorem actualSegal : Conv (Horn.segalType (rawFiber 8)) (TT.segal yAt 8) := by
  exact convSub (s:=replaceAt 0 (rawFiber 8)) (t:=replaceAt 0 (yAt 8))
    (by intro k; cases k with
        | zero => exact rawBeta
        | succ _ => exact .refl _) (Horn.segalType (.var 0))

variable (Γ : Env) (n : Nat)
theorem yAtTyped : Judges (pairStage Γ n) (yAt 8) (.univ 0) :=
  ((((yTyped Γ n).wk (I 0)).wk (I 0)).app (Judges.here.wk _)).app .here
theorem imageTyped : Judges (pairStage Γ n) (image 8) (X 8) :=
  ((((atPlane Γ n).wk (I 0)).wk (I 0)).app (Judges.here.wk _)).app .here

theorem selectedAt : Judges (pairStage Γ n) (rowData 8) (TT.hasLocal constantRow 8) := by
  let Δ := pairStage Γ n
  have h : Judges Δ (rowData 8) (TT.hasLocal atPair 8) :=
    ((((rowsTyped Γ n).wk (I 0)).wk (I 0)).app .here).app
      (.lam (.basic .interval) ((Judges.here (a:=I 0)).wk (I 0) |>.wk (I 0)))
  have l : Judges (Δ.bind LocalSelection.edge) (TT.hasLocal (free 0) 1) (.univ 0) :=
    ofOld (g:=[LocalSelection.edge]) (TT.checked 95 (by decide +kernel)) (Extends.empty.bind _)
  exact h.conv (l.inst (.lam (.basic .interval) ((yAtTyped Γ n).wk _))) lineBeta

def sgPoint := Triangle.atConstant (V 8) (image 8)
def rzPoint := app R image 8
theorem sgPointTyped : Judges (pairStage Γ n) sgPoint (TT.segal yAt 8) := by
  have u := Triangle.fiberSegal (((atFamily Γ n).wkFn (I 0)).wkFn (I 0))
    (Realization.wkInner (Realization.wkInner (atInner Γ n) (I 0)) (I 0)) (imageTyped Γ n)
  exact u.conv (Triangle.segalTyped (yAtTyped Γ n)) actualSegal
theorem rzPointTyped : Judges (pairStage Γ n) rzPoint (TT.rezk yAt 8) := by
  have h := Display.sectionAt
    (Display.sectionWk (Display.sectionWk (atComplete Γ n) (I 0)) (I 0)) (imageTyped Γ n)
  have t := (Stationary.completeTyped (pairStage Γ n)).inst (yAtTyped Γ n)
  exact h.conv t (.trans (.two (.refl _) rawBeta) .beta)

end RSTT.FlatParameters.Derivation.Promotion.Squares
