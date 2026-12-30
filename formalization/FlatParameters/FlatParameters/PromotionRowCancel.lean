import FlatParameters.PromotionRowDiagonal

/-! Use the local lift on the right to supply the contraction for its boundary. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Interpolation
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Bottom

def middle := all t fun x => eq (app (TT.side x) lo) (app (TT.diag x) lo)
def premise (e : Form) := all t fun x => all t fun y => arr (TT.localEdge a (TT.side x))
  (arr (TT.localEdge a (TT.side y)) (arr (eq (TT.diag x) (TT.diag y))
    (arr (contr (Form.fiber t (TT.toBoundary a)
      (TT.sides a (TT.side y) (TT.diag y) (app e y)))) (eq x y))))
def get := lam middle fun e =>
  lam (premise e) fun h => lam t fun x => lam t fun y =>
  lam (TT.localEdge a (TT.side x)) fun l => lam (TT.localEdge a (TT.side y)) fun n =>
  lam (eq (TT.diag x) (TT.diag y)) fun d =>
    six h x y l n d (two n (TT.diag y) (app e y))
def solveType := all t fun x => all t fun y => arr (TT.localEdge a (TT.side x))
  (arr (TT.localEdge a (TT.side y)) (arr (eq (TT.diag x) (TT.diag y)) (eq x y)))

def getType := all middle fun e => arr (premise e) solveType
def solve := app get p
theorem solveTyped (Γ : Env) : Judges (Γ.bind (family 0)) (solve 1) (arr fact solveType 1) :=
  by
    let Δ := Γ.bind (family 0)
    have ext : Extends Δ [family 0] := Extends.empty.bind _
    have hp : Judges Δ (p 1) (short 1) := ofOld (TT.checked 85 (by decide +kernel)) ext
    have hm : Judges Δ (middle 1) (.univ 0) := ofOld (TT.checked 85 (by decide +kernel)) ext
    have h := hp.conv hm (.symm (.bind (.refl _) (.two .beta .beta)))
    have x : Judges Δ (get 1) (getType 1) := ofOld (TT.checked 160 (by decide +kernel)) ext
    have c : Conv (premise p 1) (fact 1) := by
      iterate 5 apply Conv.bind (.refl _)
      refine Conv.bind ?_ (.refl _)
      exact ((conversion _ _ 75).get (by decide +kernel)).down
    have y : Judges Δ (arr fact solveType 1) (.univ 0) :=
      ofOld (TT.checked 155 (by decide +kernel)) ext
    exact (x.app h).conv y (.bind c (.refl _))

def operator := Expr.bind .lam (family 0) (.bind .lam (u 1)
  (.two .app (solve 2) (.two .app (compare.wk 0) (.var 0))))
def operatorType := Form.all family fun _ => arr u solveType

theorem operatorTyped (Γ : Env) : Judges Γ operator (operatorType 0) := by
  have x : Judges Γ (family 0) (.univ 1) := ofOld (g:=[]) (TT.checked 50 (by decide +kernel)) Extends.empty
  have w : Judges (Γ.bind (family 0)) (u 1) (.univ 0) :=
    ofOld (g:=[family 0]) (TT.checked 130 (by decide +kernel)) (Extends.empty.bind _)
  exact .lam x (.lam w (((solveTyped Γ).wk (u 1)).app
    (((compareTyped Γ).wk (u 1)).app Judges.here)))

end Bottom
end RSTT.FlatParameters.Derivation.Promotion.Interpolation
