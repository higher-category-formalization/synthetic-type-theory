import FlatParameters.GluingAssemble
import FlatParameters.ReindexTests

/-! The assembled rule over the original two-simplex. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 24000
set_option maxHeartbeats 4100000

def xCoord := lam TT.simplex fst
def yCoord := lam TT.simplex fun t => fst (snd t)
def segalCode := lam (U 0) TT.segal
def simpleCode := lam (U 0) TT.simplicial
def hornCode := lam (arr TT.simplex (U 0)) Triangle.innerOn

def actualRows := rowsTest TT.simplex segalCode hornCode
def actualCut := cutTest I TT.simplex lo xCoord yCoord simpleCode hornCode
def actualTest := assembled I TT.simplex lo xCoord yCoord segalCode simpleCode hornCode

theorem actualRowsTyped (Γ : Env) : Judges Γ (actualRows 0) (.univ 1) :=
  closed (TT.checked 165 (by decide +kernel)) Γ
theorem actualCutTyped (Γ : Env) : Judges Γ (actualCut 0) (.univ 1) :=
  closed (TT.checked 165 (by decide +kernel)) Γ

theorem rowsBeta : Conv (displayTest hornOn 0) (actualRows 0) := by
  iterate 3 apply Conv.bind (.refl _)
  exact .bind (.symm .beta) (.refl _)

theorem cutBeta : Conv (innerCut 0) (actualCut 0) := by
  iterate 2 apply Conv.bind (.refl _)
  apply Conv.bind
  · exact .bind (.refl _) (.symm .beta)
  · apply Conv.bind (.refl _)
    apply Conv.two (.refl _)
    apply Conv.bind (.refl _)
    apply Conv.bind
    · exact .symm (.trans .beta (.two (.two (.two (.refl _) .beta) .beta) (.refl _)))
    · exact .refl _

def atShape := evaluate (evaluate (evaluate (evaluate (assemble 0) (I 0) (TT.simplex 0))
  (lo 0) Triangle.row) Triangle.column Realization.segalCode) Categories.simplicial Triangle.hornTest
def assembleOp (v : Expr) := evaluate atShape byHorn (cutSquare v)

theorem atShapeTyped (Γ : Env) :
    Judges Γ atShape (arr actualRows (arr actualCut actualTest) 0) := by
  have h : Judges Γ (assemble 0) (assembleArgs 0) := assembleChecked.closed 0 Γ
  have w := (((h.app (.basic .interval)).app (Triangle.shapeTyped Γ)).app
    (.basic .lo)).app (Triangle.rowTyped Γ)
  exact (((w.app (Triangle.columnTyped Γ)).app (Realization.codeTyped Γ)).app
    (Categories.simplicialTyped Γ)).app (Triangle.hornTestTyped Γ)

theorem assembleTyped {Γ : Env} {v : Expr} (hv : Judges Γ v (unary 0)) :
    Judges Γ (assembleOp v) (actualTest 0) := by
  have x := (byHornTyped Γ).conv (actualRowsTyped Γ) rowsBeta
  have y := (cutSquareTyped hv).conv (actualCutTyped Γ) cutBeta
  exact ((atShapeTyped Γ).app x).app y

end RSTT.FlatParameters.Derivation.GluingHorn
