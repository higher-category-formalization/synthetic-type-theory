import FlatParameters.PromotionRebuild
import FlatParameters.PromotionConstantRows

/-! Obtain the endpoint laws for every normalized row from the pointwise computation on constant lines. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Interpolation
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Units
open Corners.Trace
open Corners.Trace.Rows (D H)
def twice (Γ : Env) := ((Input.stage Γ).bind (I 0)).bind (I 0)

def c (i j : Form) := two D i j
def straight (i j : Form) := Promotion.horizontal D j (constLine I i)
def byPoint (i j : Form) := two H j (constLine I i)
def lifted (i j x : Form) := fst (app (byPoint i j) x)

def i := free 2
def j := free 3
def x := free 4

theorem pointTyped (Γ : Env) : Judges (twice Γ) (c i j 4) (.univ 0) :=
  ofOld (TT.checked 55 (by decide +kernel)) (Extends.bind (Extends.bind (Rows.ext Γ) _) _)

theorem lineTyped (Γ : Env) :
    Judges (twice Γ) (byPoint i j 4) (TT.hasLocal (constLine I (c i j)) 4) := by
  let Δ := twice Γ
  have v := (((Judges.here (Γ:=Γ.bind Input.d) (a:=Input.h)).wk (I 0)).wk (I 0))
  have h : Judges Δ (byPoint i j 4) (TT.hasLocal (straight i j) 4) :=
    (v.app .here).app (.lam (.basic .interval)
      (((Judges.here (Γ:=Input.stage Γ) (a:=I 0)).wk (I 0)).wk (I 0)))
  have l : Judges (Δ.bind LocalSelection.edge) (TT.hasLocal (free 0) 1) (.univ 0) :=
    ofOld (g:=[LocalSelection.edge]) (TT.checked 100 (by decide +kernel)) (Extends.empty.bind _)
  have a : Conv (straight i j 4) (constLine I (c i j) 4) :=
    .bind (.refl _) (.two (.two (.refl _) .beta) (.refl _))
  exact h.conv (l.inst (.lam (.basic .interval) ((pointTyped Γ).wk _)))
    (convSub (s:=replaceAt 0 (straight i j 4)) (t:=replaceAt 0 (constLine I (c i j) 4))
      (by intro k; cases k with
          | zero => exact a
          | succ k => exact .refl _) (TT.hasLocal (free 0) 1))

def stationary := Squares.stationaryRows D H
theorem stationaryTyped (Γ : Env) : Judges (Input.stage Γ) (stationary 2) (.univ 0) := by
  have a := pointTyped Γ
  have b := a.wk (c i j 4)
  have v : Judges ((twice Γ).bind (c i j 4)) (x 5) (c i j 5) := Judges.here
  have l := ((lineTyped Γ).wk (c i j 4)).app
    (v.conv (.app (.lam (.basic .interval) (b.wk (I 0))) (.basic .lo)) (.symm .beta))
  have y := ((l.fst.wk (I 0)).app Judges.here).conv (b.wk (I 0)) .beta
  exact .pi (.basic .interval) (.pi (.basic .interval) (.pi a (.pi (.basic .interval)
    (.ident (b.wk (I 0)) y (v.wk (I 0))))))

end Units
end RSTT.FlatParameters.Derivation.Promotion.Interpolation
