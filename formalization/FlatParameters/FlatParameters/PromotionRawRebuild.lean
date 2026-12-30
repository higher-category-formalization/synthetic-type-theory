import FlatParameters.PromotionEndpoint

/-! Instantiate the interpolation criterion with the transports of the chosen local lifts. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Interpolation
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Square
open Corners.Trace
open Corners.Trace.Rows (D H A)
def N := onRows I lo hi meet join starts stops D (select D H)
def datum := onRows (free 0) (free 1) (free 2) (free 3) (free 4)
  (free 6) (free 7) (free 8) (free 9)
def typ := horizontal (free 0) (free 3) (free 8)
theorem datumChecked : Every Rows.scope.env (datum 10) (typ 10) := by
  have h := ((check (colimits 105) Rows.scope (embed (datum 10)) (typ 10)).get
    (by decide +kernel)).down
  rw [raw_embed] at h
  exact h

theorem nTyped (Γ : Env) : Judges (Input.stage Γ) (N 2) (horizontal I meet D 2) := by
  have h : Rises 0 Rows.scope.env Rows.scope.env := by
    iterate 10 apply Rises.snoc
    exact Rises.empty 0 _
  exact (datumChecked h).replace (Rows.assignment Γ)

def normalization :=
  evaluate (evaluate (evaluate (evaluate (evaluate rowsOp (I 0) (lo 0)) (hi 0) (meet 0))
    (join 0) (same 0)) (.basic .joinAbsorb) (.basic .intervalSet)) (starts 0) (stops 0)
def rowType := all (domain I) fun d => all (across I lo hi d) fun t =>
  arr (constants I d t) (stationaryAt I d same (onRows I lo hi meet join starts stops d t))
theorem normalizationTyped (Γ : Env) : Judges Γ normalization (rowType 0) := by
  have v : Judges Γ rowsOp (finalType 0) := rowsReady.closed 0 Γ
  have h := (((v.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app (.basic .meet)
  have p := (((h.app (.basic .join)).app (.basic .leSelf)).app (.basic .joinAbsorb)).app
    (.basic .intervalSet)
  exact (p.app (startsTyped Γ)).app (stopsTyped Γ)

def raw := preconditions I lo hi meet same low D N (Extension.Q D)
def returnsAt := Expr.two .app (evaluate normalization (D 3) (select D H 3))
  (.two .app (Units.endpoint 3) (.var 0))
def rawProof := Expr.bind .lam (Units.stationary 2)
  (evaluate (evaluate onSquare (D 3) (N 3)) returnsAt (Extension.Q D 3))

theorem rawTyped (Γ : Env) : Judges (Input.stage Γ) rawProof (arr Units.stationary raw 2) := by
  let Δ := Input.stage Γ
  let b := Units.stationary 2
  have d : Judges Δ (D 2) Input.d := (Judges.here (Γ:=Γ) (a:=Input.d)).wk Input.h
  have m := (((normalizationTyped Δ).app d).app (Input.selectTyped Γ)).wk b
  have u : Judges (Δ.bind b) (.var 0) (Units.stationary 3) := Judges.here
  have y : Judges (Δ.bind b) (.two .app (Units.endpoint 3) (.var 0)) (Units.spec 3) :=
    ((Units.endpointTyped Γ).wk b).app u
  have p : Judges (Δ.bind b) returnsAt (stationaryAt I D same N 3) := m.app y
  have k := (((onSquareTyped Δ).app d).app (nTyped Γ)).wk b
  exact .lam (Units.stationaryTyped Γ) ((k.app p).app ((Extension.qTyped Γ).wk b))

end Square
end RSTT.FlatParameters.Derivation.Promotion.Interpolation
