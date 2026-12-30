import FlatParameters.Glue36Compare
import FlatParameters.ConstantUnit

/-! At the upper endpoint the normalized lift is stationary. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace Open
open GluingHorn (mapTo)
def tip := highLine I hi
def constantBase := overLine x u tip
def constantCurve := mapTo I a constantBase
def constantTarget := const I upper
def choiceAtTop := app w constantBase
def initialPoint := free 4
def common := app (fst (app choiceAtTop initialPoint)) hi
def shifted := two step hi initialPoint
def upperEnd := two maps tip initialPoint
def topTest := TT.segal upper
def complete := TT.rezk upper
def station (s r : Expr) := evaluate (evaluate Stationary.onLifts (upper 4) s) r (choiceAtTop 4)
def pathAtTop := two (fun _ => supply upperOp) curve maps
def pointwise := all upper fun z => all I fun j =>
  eq (app (fst (app choiceAtTop z)) j) z

variable (Γ : Env) (n : Nat)
theorem topReady : Judges (point Γ n) (upper 4) (.univ 0) :=
  (curveReady Γ n).app (.basic .hi)
theorem choiceTyped : Judges (point Γ n) (choiceAtTop 4) (TT.hasLocal constantTarget 4) := by
  have b := ((baseSorted Γ n).wk (x 3)).wk (I 4)
  have k : Judges (point Γ n) (constantBase 4) (arr I base 4) :=
    .lam (.basic .interval) (.pack b ((uReady Γ n).wk (I 4))
      ((Judges.lam (Judges.basic .interval) (Judges.basic .hi)).app .here))
  have h : Judges ((point Γ n).bind LocalSelection.edge) (TT.hasLocal (free 0) 1) (.univ 0) :=
    ofOld (g:=[LocalSelection.edge]) (TT.checked 95 (by decide +kernel)) (Extends.empty.bind _)
  have t : Judges (point Γ n) (constantTarget 4) LocalSelection.edge :=
    .lam (.basic .interval) ((topReady Γ n).wk (I 4))
  have v : Conv (constantCurve 4) (constantTarget 4) :=
    ((conversion _ _ 45).get (by decide +kernel)).down
  exact (((wReady Γ n).wk (x 3)).app k).conv (h.inst t)
    (convSub (s:=replaceAt 0 (constantCurve 4)) (t:=replaceAt 0 (constantTarget 4))
      (by intro j; cases j with
          | zero => exact v
          | succ j => exact .refl _) (TT.hasLocal (free 0) 1))

theorem atTip {s r : Expr} (hs : Judges (point Γ n) s (topTest 4))
    (hr : Judges (point Γ n) r (complete 4)) :
    Judges (point Γ n) (station s r) (pointwise 4) := by
  have t := (Stationary.ruleTyped (point Γ n)).app (topReady Γ n)
  exact ((t.app hs).app hr).app (choiceTyped Γ n)

theorem atTopPath : Judges (point Γ n) (pathAtTop 4)
    (compatible hi curve (app maps tip) step 4) :=
  ((highTyped (point Γ n)).app (curveReady Γ n)).app (movesReady Γ n)

def contraction (s r : Expr) :=
  Expr.bind .lam (upper 4)
    (concat 0 (upper 5) (shifted 5) (common 5) (initialPoint 5)
      (reverse 0 (upper 5) (common 5) (shifted 5) (.two .app ((pathAtTop 4).wk 0) (.var 0)))
      (evaluate ((station s r).wk 0) (.var 0) (hi 0)))
theorem unitTyped {s r : Expr} (hs : Judges (point Γ n) s (topTest 4))
    (hr : Judges (point Γ n) r (complete 4)) :
    Judges (point Γ n) (contraction s r) (unit 4) := by
  have z : Judges ((point Γ n).bind (upper 4)) (initialPoint 5) (upper 5) := .here
  have a := (topReady Γ n).wk (upper 4)
  have y := z.conv ((Judges.lam (Judges.basic .interval) (a.wk (I 5))).app (.basic .lo)) (.symm .beta)
  have v : Judges ((point Γ n).bind (upper 4)) (common 5) (upper 5) :=
    ((((choiceTyped Γ n).wk (upper 4)).app y).fst.app (.basic .hi)).conv a .beta
  have d := (((shiftReady Γ n).app (.basic .hi)).wk (upper 4)).app z
  have e := ((atTopPath Γ n).wk (upper 4)).app z
  have p : Conv (upperEnd 5) (common 5) := ((conversion _ _ 45).get (by decide +kernel)).down
  have q := e.conv (.ident a v d) (.two p (.refl _))
  have l := (((atTip Γ n hs hr).wk (upper 4)).app z).app (.basic .hi)
  exact .lam (topReady Γ n) (Judges.concat a d v z (Judges.reverse a v d q) l)
end Open

end RSTT.FlatParameters.Derivation.Glue36
