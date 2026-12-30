import FlatParameters.PromotionRebuildAt

/-! Recovery of a triangle with locally cocartesian bottom edge from its diagonal. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Interpolation
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

open Corners.Trace

def recovery := Extension.block Square.atData
def recoveryType := all (domain I) fun d => all (rows d) fun w =>
  let a := bottom I lo d
  arr (Pointed.given a) (arr (Realization.segal a) (arr (TT.innerAt (lam I fun _ => a))
    (arr (constantValue I lo a (take d w)) (arr (literalUnit d w)
    (arr (Squares.stationaryRows d w) (arr (detection I lo hi meet d)
      (Extension.reconstruction d w)))))))

theorem recoverTyped (Γ : Env) : Judges Γ recovery (recoveryType 0) := by
  have r := Extension.rezTyped Γ
  have s := (Extension.segTyped Γ).wk (Extension.rez 2)
  have j := ((Rows.innerTyped Γ).wk (Extension.rez 2)).wk (Extension.seg 3)
  have c := (((Rows.constantTyped Γ).wk (Extension.rez 2)).wk (Extension.seg 3)).wk (Rows.J 4)
  have u := ((((Input.unitTyped Γ).wk (Extension.rez 2)).wk (Extension.seg 3)).wk
    (Rows.J 4)).wk (Rows.C 5)
  exact .lam (Input.dTyped Γ) (.lam (Input.hTyped Γ) (.lam r (.lam s (.lam j
    (.lam c (.lam u (Square.atDataTyped Γ)))))))

end RSTT.FlatParameters.Derivation.Promotion.Interpolation
