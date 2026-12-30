import FlatParameters.PromotionSquareInner

namespace RSTT.FlatParameters.Derivation.Promotion.Squares
open TT TT.Form TT.Induction Disjunction Horn Geometry Computation
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def applyTo (p : Expr) := evaluate (evaluate p (Y 6) (selected 6)) (diagSeg 6) (diagR 6)
def bindInputs (n : Nat) (p : Expr) := Expr.bind .lam (.univ n)
  (.bind .lam parameter (.bind .lam completeness (.bind .lam innerness
    (.bind .lam choices (.bind .lam plane p)))))

def atSquares (n : Nat) (q : Expr) := Expr.bind .pi (.univ n)
  (.bind .pi parameter (.bind .pi completeness (.bind .pi innerness
    (.bind .pi choices (.bind .pi plane q)))))
def localAt (d w : Form) :=
  all (app (bottom I lo d) lo) fun x =>
    TT.localEdge (bottom I lo d) (Corners.Trace.Rows.lhs d w x)
def sideEvidence := Expr.two .app (applyTo Computation.side) (fill 6)

theorem underInputs {Γ : Env} {n : Nat} {p q : Expr} (h : Judges (context Γ n) p q) :
    Judges Γ (bindInputs n p) (atSquares n q) :=
  .lam (.typeU n) (.lam (Judges.fn Judges.here (.typeU 0))
    (.lam (completenessTyped Γ n) (.lam (innernessTyped Γ n)
      (.lam (choicesTyped Γ n) (.lam (planeTyped Γ n) h)))))

variable (Γ : Env) (n : Nat)
theorem diagonalTyped : Judges Γ (bindInputs n (applyTo marking))
    (atSquares n (markAt Y selected 6)) := by
  apply underInputs
  have s := ((markingTyped (context Γ n)).app (yTyped Γ n)).app (rowsTyped Γ n)
  exact (s.app (segTyped Γ n)).app (rTyped Γ n)

theorem rimTyped : Judges Γ (bindInputs n (applyTo boundary))
    (atSquares n (boundAt Y selected 6)) := by
  apply underInputs
  have s := ((boundaryTyped (context Γ n)).app (yTyped Γ n)).app (rowsTyped Γ n)
  exact (s.app (segTyped Γ n)).app (rTyped Γ n)

theorem localTyped : Judges Γ (bindInputs n sideEvidence)
    (atSquares n (localAt Y selected 6)) := by
  apply underInputs
  have s := ((Computation.sideTyped (context Γ n)).app (yTyped Γ n)).app (rowsTyped Γ n)
  exact ((s.app (segTyped Γ n)).app (rTyped Γ n)).app (fillTyped Γ n)

end RSTT.FlatParameters.Derivation.Promotion.Squares
