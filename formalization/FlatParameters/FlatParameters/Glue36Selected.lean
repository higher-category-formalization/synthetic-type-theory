import FlatParameters.Glue36Context

/-! Apply the chosen lifts to the identity line and all its reparametrizations. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace Open
open GluingHorn (mapTo)
def l := free 4
def v := overLine x u l
def moving := mapTo I a v
def slice := app curve (app l lo)
def endSlice := app curve (app l hi)
def line (Γ : Env) (n : Nat) := (point Γ n).bind (arr I I 4)

variable (Γ : Env) (n : Nat)
theorem overReady : Judges (line Γ n) (v 5) (arr I base 5) := by
  have c : Judges (line Γ n) (l 5) (arr I I 5) := .here
  have b := (((baseSorted Γ n).wk (x 3)).wk (arr I I 4)).wk (I 5)
  have j := ((uReady Γ n).wk (arr I I 4)).wk (I 5)
  exact .lam (.basic .interval) (.pack b j ((c.wk (I 5)).app .here))

theorem movingReady : Judges (line Γ n) (moving 5) LocalSelection.edge := by
  have d := (((aReady Γ n).wk (x 3)).wk (arr I I 4)).wk (I 5)
  exact .lam (.basic .interval) (d.app (((overReady Γ n).wk (I 5)).app .here))

theorem movesReady : Judges (point Γ n) (maps 4) (moves I lo hi curve 4) := by
  have c : Judges (line Γ n) (l 5) (arr I I 5) := .here
  have d := (curveReady Γ n).wk (arr I I 4)
  have k := (((wReady Γ n).wk (x 3)).wk (arr I I 4)).app (overReady Γ n)
  have b : Judges (line Γ n) (slice 5) (.univ 0) := d.app (c.app (.basic .lo))
  have e : Judges (line Γ n) (endSlice 5) (.univ 0) := d.app (c.app (.basic .hi))
  have y : Judges ((line Γ n).bind (slice 5)) (.var 0) (app moving lo 6) :=
    (Judges.here (Γ:=line Γ n) (a:=slice 5)).conv
      (((movingReady Γ n).app (.basic .lo)).wk _) ((conversion _ _ 45).get (by decide +kernel)).down
  have q := ((k.wk (slice 5)).app y).fst.app (.basic .hi)
  exact .lam (Judges.fn (.basic .interval) (.basic .interval))
    (.lam b (q.conv (e.wk _) ((conversion _ _ 45).get (by decide +kernel)).down))

theorem verticalReady : Judges (point Γ n) (Transport35.along x u 4) (arr I base 4) :=
  .lam (.basic .interval) (.pack (((baseSorted Γ n).wk (x 3)).wk (I 4))
    ((uReady Γ n).wk (I 4)) .here)

theorem verticalChoice : Judges (context Γ n) (Transport35.selected x w 3)
    (Transport35.lifts x a 3) := by
  have d := ((wReady Γ n).wk (x 3)).app (verticalReady Γ n)
  have h : Judges ((point Γ n).bind LocalSelection.edge) (TT.hasLocal (free 0) 1) (.univ 0) :=
    ofOld (g:=[LocalSelection.edge]) (TT.checked 95 (by decide +kernel)) (Extends.empty.bind _)
  have e : Conv (mapTo I a (Transport35.along x u) 4) (curve 4) :=
    .bind (.refl _) (.two (.refl _) .beta)
  exact .lam (xReady Γ n) (d.conv (h.inst (curveReady Γ n))
    (convSub (s:=replaceAt 0 (mapTo I a (Transport35.along x u) 4)) (t:=replaceAt 0 (curve 4))
      (by intro k; cases k with
          | zero => exact e
          | succ k => exact .refl _) (TT.hasLocal (free 0) 1)))

def rawIncoming := all x fun y =>
  arr (app (Transport35.vertical x a y) lo) (app (Transport35.vertical x a y) hi)
theorem incomingReady : Judges (context Γ n) (α 3) (rawIncoming 3) := by
  have r := ((verticalChoice Γ n).wk (x 3)).app (uReady Γ n)
  have b := (curveReady Γ n).app (.basic .lo)
  exact .lam (xReady Γ n) (.lam b (((r.wk (lower 4)).app .here).fst.app (.basic .hi)))

theorem mapReady : Judges (point Γ n) (introLine 4) (arr lower upper 4) :=
  ((incomingReady Γ n).wk (x 3)).app (uReady Γ n)

end Open

end RSTT.FlatParameters.Derivation.Glue36
