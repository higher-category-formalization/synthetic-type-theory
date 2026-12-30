import FlatParameters.DiagonalCutAssembly

/-! Locality for unary interval maps transfers invertibility of
diagonal restriction to a zero cut of a simplicial family. -/
namespace RSTT.FlatParameters.Derivation.RelativeGluing
open TT TT.Form DiagonalCut
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

def diagonalCutType := all (arr I I) fun k => all (arr TT.simplex (U 0)) fun d =>
  arr (all TT.simplex fun z => TT.simplicial (app d z))
    (arr (orth I TT.simplex TT.diagonal d)
      (orth I TT.simplex TT.diagonal
        (lam TT.simplex fun z => arr (eq (app k (fst z)) lo) (app d z))))

def cutLine := evaluate (.two .app (Horn.shapeArgs proof) (.basic .orderUnique))
  (.basic .leSelf) (.basic .meetComm)
def diagonalCutOp (v : Expr) := Expr.two .app cutLine v

theorem cutLineTyped (Γ : Env) : Judges Γ cutLine
    (arr GluingHorn.LocalCut.localUnary diagonalCutType 0) := by
  have t := DiagonalCut.proofTyped Γ
  have k := (((((((t.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .intervalSet)).app (.basic .botLe)).app (.basic .leTop)).app
    (.basic .orderUnique)
  exact (k.app (.basic .leSelf)).app (.basic .meetComm)

theorem diagonalCutTyped {Γ : Env} {v : Expr}
    (hv : Judges Γ v (GluingHorn.LocalCut.localUnary 0)) :
    Judges Γ (diagonalCutOp v) (diagonalCutType 0) :=
  (cutLineTyped Γ).app hv

end RSTT.FlatParameters.Derivation.RelativeGluing
