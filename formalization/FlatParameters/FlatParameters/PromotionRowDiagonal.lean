import FlatParameters.PromotionRowEquality

/-! Specialize the diagonal comparison to the literal boundary and local condition. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Interpolation
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Bottom
def family := arr I (U 0)
def a := free 0
def s := TT.dsections a
def t := TT.dtriangle a
def k := Geometry.eval I a lo
def q := lam s (TT.localEdge a)
def u := Extension.uniqueSide (app a lo) s k q
def f := lam t TT.side
def g := lam t TT.diag
def p := lam t TT.common
def rel := all t fun z => eq (app k (app f z)) (app k (app g z))
def short := all t fun z => eq (three z lo lo (app low lo)) (three z lo lo (app same lo))
def restriction := rimOn s k t f g p
def raw := all t fun x => all t fun y => arr (app q (app f x)) (arr (app q (app f y))
  (arr (eq (app g x) (app g y)) (arr (contr (Form.fiber t restriction (app restriction y))) (eq x y))))
def fact := all t fun x => all t fun y => arr (TT.localEdge a (TT.side x))
  (arr (TT.localEdge a (TT.side y)) (arr (eq (TT.diag x) (TT.diag y))
    (arr (contr (Form.fiber t (TT.toBoundary a)
      (TT.sides a (TT.side y) (TT.diag y) (TT.common y)))) (eq x y))))

def unmarked := four diagonalOp (app a lo) s k q
def compare := Expr.bind .lam (u 1)
  (evaluate (evaluate (.two .app (unmarked 2) (.var 0)) (t 2) (f 2)) (g 2) (p 2))

theorem rawTyped (Γ : Env) : Judges (Γ.bind (family 0)) compare (arr u raw 1) := by
  let Δ := Γ.bind (family 0)
  have ext : Extends Δ [family 0] := Extends.empty.bind _
  have h : Judges Δ (diagonalOp 0) (diagonalLaw 0) := diagonalReady.closed 0 Δ
  have x : Judges Δ (app a lo 1) (.univ 0) := ofOld (TT.checked 65 (by decide +kernel)) ext
  have y : Judges Δ (s 1) (.univ 0) := ofOld (TT.checked 65 (by decide +kernel)) ext
  have z : Judges Δ (k 1) (arr s (app a lo) 1) := ofOld (TT.checked 65 (by decide +kernel)) ext
  have m : Judges Δ (q 1) (arr s (U 0) 1) := ofOld (TT.checked 125 (by decide +kernel)) ext
  have n : Judges Δ (u 1) (.univ 0) := ofOld (TT.checked 140 (by decide +kernel)) ext
  have l : Judges Δ (t 1) (.univ 0) := ofOld (TT.checked 65 (by decide +kernel)) ext
  have i : Judges Δ (f 1) (arr t s 1) := ofOld (TT.checked 75 (by decide +kernel)) ext
  have j : Judges Δ (g 1) (arr t s 1) := ofOld (TT.checked 75 (by decide +kernel)) ext
  have ep : Judges Δ (p 1) (short 1) := ofOld (TT.checked 115 (by decide +kernel)) ext
  have et : Judges Δ (rel 1) (.univ 0) := ofOld (TT.checked 115 (by decide +kernel)) ext
  have e := ep.conv et ((conversion _ _ 35).get (by decide +kernel)).down
  have d := ((((h.app x).app y).app z).app m).wk (u 1)
  have w := (((d.app Judges.here).app (l.wk (u 1))).app (i.wk (u 1))).app (j.wk (u 1))
  exact .lam n (w.app (e.wk (u 1)))

theorem beta : Conv (raw 2) (fact 2) := by
  iterate 2 apply Conv.bind (.refl _)
  iterate 2 apply Conv.bind (.trans (.two (.refl _) .beta) .beta)
  apply Conv.bind (.two .beta .beta)
  refine Conv.bind ?_ (.refl _)
  exact ((conversion _ _ 70).get (by decide +kernel)).down

theorem compareTyped (Γ : Env) : Judges (Γ.bind (family 0)) compare (arr u fact 1) :=
  (rawTyped Γ).conv (ofOld (a:=.univ 0) (g:=[family 0]) (TT.checked 145 (by decide +kernel)) (Extends.empty.bind _))
    (.bind (.refl _) beta)

end Bottom
end RSTT.FlatParameters.Derivation.Promotion.Interpolation
