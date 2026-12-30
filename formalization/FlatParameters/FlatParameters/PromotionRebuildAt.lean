import FlatParameters.PromotionRebuildBeta

/-! Apply unicity of the marked side and the comparison with the chosen identity lift. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Interpolation
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Square
open Corners.Trace
open Corners.Trace.Rows (D H A)

def inject := Expr.two .app (.two .app Bottom.operator (A 4)) Extension.marked
def uniqueAt := Extension.uniqueSide (app A lo) (TT.dsections A)
  (Geometry.eval I A lo) (Extension.Q D)

theorem uniqueAtTyped (Γ : Env) : Judges (Input.stage Γ) (uniqueAt 2) (.univ 0) := by
  have h : Judges ((Input.stage Γ).bind (Bottom.family 0)) (Bottom.u 1) (.univ 0) :=
    ofOld (g:=[Bottom.family 0]) (TT.checked 140 (by decide +kernel)) (Extends.empty.bind _)
  exact h.inst (Rows.rowTyped Γ)

theorem injectTyped (Γ : Env) : Judges (Extension.complete Γ) inject (injective 4) := by
  have q := ((uniqueAtTyped Γ).wk (Extension.rez 2)).wk (Extension.seg 3)
  have h := ((Rows.rowTyped Γ).wk (Extension.rez 2)).wk (Extension.seg 3)
  have v := (Extension.markedTyped Γ).conv q (.bind (.symm .beta) (.refl _))
  exact ((Bottom.operatorTyped (Extension.complete Γ)).app h).app v

def assumptions := arr test Extension.input
def toStage := ((((rawProof.wk 0).wk 0).wk 0).wk 0).wk 0
def atData := Expr.bind .lam (Units.stationary 7)
  (Expr.two .app (evaluate rawProofW (.var 0) injectW) (Extension.accepted.wk 0))
  where
    rawProofW := toStage.wk 0
    injectW := (((inject.wk 0).wk 0).wk 0).wk 0

theorem stationarity (Γ : Env) : Judges (Extension.context Γ) (Units.stationary 7) (.univ 0) :=
  (((((Units.stationaryTyped Γ).wk (Extension.rez 2)).wk (Extension.seg 3)).wk
    (Rows.J 4)).wk (Rows.C 5)).wk (Extension.unit 6)

theorem atDataTyped (Γ : Env) :
    Judges (Extension.context Γ) atData (arr Units.stationary assumptions 7) := by
  let b := Units.stationary 7
  have h : Judges (Extension.context Γ) toStage (arr Units.stationary goal 7) :=
    (((((goalProofTyped Γ).wk (Extension.rez 2)).wk (Extension.seg 3)).wk
      (Rows.J 4)).wk (Rows.C 5)).wk (Extension.unit 6)
  have x := ((((injectTyped Γ).wk (Rows.J 4)).wk (Rows.C 5)).wk (Extension.unit 6)).wk b
  have u : Judges ((Extension.context Γ).bind b) (.var 0) (Units.stationary 8) := Judges.here
  have p := ((h.wk b).app u).app x
  exact .lam (stationarity Γ) (p.app ((Extension.acceptedTyped Γ).wk b))

end Square
end RSTT.FlatParameters.Derivation.Promotion.Interpolation
