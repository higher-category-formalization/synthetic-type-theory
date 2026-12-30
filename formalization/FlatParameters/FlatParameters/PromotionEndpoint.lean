import FlatParameters.PromotionStationary

/-! On constant lines, use the pointwise computation at the upper endpoint. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Interpolation
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Units
open Corners.Trace
open Corners.Trace.Rows (D H)

def spec := constants I D (select D H)
def raw := all I fun y => all I fun z => all (c z y) fun w => eq (app (lifted z y w) hi) w
def endpoint := lam stationary fun h =>
  lam I fun y => lam I fun z => lam (c z y) fun w => four h z y w hi

theorem swapTyped (Γ : Env) : Judges (twice Γ) (c j i 4) (.univ 0) :=
  ofOld (TT.checked 55 (by decide +kernel)) (Extends.bind (Extends.bind (Rows.ext Γ) _) _)

theorem specTyped (Γ : Env) : Judges (Input.stage Γ) (spec 2) (.univ 0) := by
  let Δ := twice Γ
  have d : Judges Δ (D 4) Input.d :=
    (((Judges.here (Γ:=Γ) (a:=Input.d)).wk Input.h).wk (I 0)).wk (I 0)
  have y : Judges Δ (i 4) (I 0) := (Judges.here (Γ:=Input.stage Γ) (a:=I 0)).wk (I 0)
  have z : Judges Δ (j 4) (I 0) := Judges.here
  have l := Judges.lam (.basic .interval) (z.wk (I 0))
  have k := ((Input.selectTyped Γ).wk (I 0)).wk (I 0)
  have q := ((k.app y).app l).wk (c j i 4)
  have e := (((d.app (l.app (.basic .lo))).app y).wk (c j i 4))
  have v : Judges (Δ.bind (c j i 4)) (x 5) (c j i 5) := Judges.here
  have w := q.app (v.conv e (.two (.two (.refl _) (.symm .beta)) (.refl _)))
  have a := swapTyped Γ
  have p := w.conv (a.wk (c j i 4)) (.two (.two (.refl _) .beta) (.refl _))
  exact .pi (.basic .interval) (.pi (.basic .interval)
    (.pi a (.ident (a.wk (c j i 4)) p v)))

theorem rawTyped (Γ : Env) : Judges (Input.stage Γ) (endpoint 2) (arr stationary raw 2) := by
  let Δ := ((Input.stage Γ).bind (stationary 2)).bind (I 0)
  have b : Judges (Δ.bind (I 0)) (c (free 4) (free 3) 5) (.univ 0) :=
    ofOld (TT.checked 60 (by decide +kernel))
      (Extends.bind (Extends.bind (Extends.bind (Rows.ext Γ) _) _) _)
  have l := ((((Judges.here (Γ:=Input.stage Γ) (a:=stationary 2)).wk (I 0)).wk
    (I 0)).wk (c (free 4) (free 3) 5))
  have v := (Judges.here (Γ:=Δ) (a:=I 0)).wk (c (free 4) (free 3) 5)
  have u := ((Judges.here (Γ:=(Input.stage Γ).bind (stationary 2)) (a:=I 0)).wk
    (I 0)).wk (c (free 4) (free 3) 5)
  exact .lam (stationaryTyped Γ) (.lam (.basic .interval) (.lam (.basic .interval)
    (.lam b ((((l.app v).app u).app .here).app (.basic .hi)))))

theorem endpointTyped (Γ : Env) : Judges (Input.stage Γ) (endpoint 2) (arr stationary spec 2) := by
  have p : Conv (raw 3) (spec 3) := by
    iterate 3 apply Conv.bind (.refl _)
    exact ((conversion _ _ 40).get (by decide +kernel)).down
  exact (rawTyped Γ).conv (.pi (stationaryTyped Γ) ((specTyped Γ).wk (stationary 2)))
    (.bind (.refl _) p)

end Units
end RSTT.FlatParameters.Derivation.Promotion.Interpolation
