import FlatParameters.Glue36PairwiseTest
import FlatParameters.Glue36ShiftSort

/-! Form the marking test for the explicit formula in two coordinates. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open Promotion.DiagramTest (P)
def pairMap (x a w v k : Form) :=
  lam I fun j => app (atPoint x a w (app v j)) (app k j)
def pairwise (x a w : Form) := all (arr I x) fun v => all (arr I I) fun k =>
  let input := row x a v k
  let output := row x (bundle x a w) v k
  GlueLift.preserves I input (pairMap x a w v k) (app P input) (app P output)

namespace Open.ShiftTest
def goal := row x target v k
def h := pairMap x a w v k
def onSection := GlueLift.project I h t
def ix := free 6
def coordinate := app v ix
def level := app k ix
def lifted := app (atPoint x a w coordinate) level
def familyAt := Transport35.vertical x a coordinate
def dataAt := app (incoming x a w) coordinate
def branchAt := range I lo hi familyAt dataAt
def imageAt := glued (app familyAt lo) (app familyAt hi) dataAt (eq level lo)

variable (Γ : Env) (n : Nat)
theorem goalTyped : Judges (lines Γ n) (goal 5) LocalSelection.edge := by
  have p := ((onPath Γ n).wk (I 5)).app .here
  have q := ((atHeight Γ n).wk (I 5)).app .here
  have b : Judges (lines Γ n) (target 5) (arr base (U 0) 5) :=
    ((targetReady Γ n).wk path).wk height
  exact .lam (.basic .interval)
    ((b.wk (I 5)).app (.pack ((sort Γ n).wk (I 5)) p q))

theorem atTyped : Judges (index Γ n) (atPoint x a w coordinate 7) (branchAt 7) := by
  have p := (((onPath Γ n).wk source).wk (I 6)).app .here
  have u := (pairReady Γ n).ren (RenOK.under (RenOK.weak (μ:=.plain) (b:=path)))
  have v := u.ren (RenOK.under (RenOK.weak (μ:=.plain) (b:=height)))
  have y := v.ren (RenOK.under (RenOK.weak (μ:=.plain) (b:=source)))
  have z := y.ren (RenOK.under (RenOK.weak (μ:=.plain) (b:=I 6)))
  exact z.inst p
theorem sendTyped : Judges (index Γ n) (lifted 7) (arr (app input ix) (app goal ix) 7) := by
  have q := (((atHeight Γ n).wk source).wk (I 6)).app .here
  have v : Judges (index Γ n) (lifted 7) (arr (app familyAt level) imageAt 7) :=
    (atTyped Γ n).app q
  have e := (((atInput Γ n).wk source).wk (I 6)).app .here
  have f := (((goalTyped Γ n).wk source).wk (I 6)).app .here
  exact v.conv (e.fn f) ((conversion _ _ 60).get (by decide +kernel)).down

end Open.ShiftTest

end RSTT.FlatParameters.Derivation.Glue36
