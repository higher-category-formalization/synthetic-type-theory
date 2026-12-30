import FlatParameters.RelativeGlueCut
import FlatParameters.RelativeGlueHorn

/-! On each horn, F₁ supplies the section on the first component
of the glue. F₀ and F₁ supply the sections of every fiber of α. -/
namespace RSTT.FlatParameters.Derivation.RelativeGluing
open TT TT.Form TT.Induction Disjunction
open GluingHorn (simpleCode hornCode xCoord yCoord actualCut)
set_option maxRecDepth 26000
set_option maxHeartbeats 4800000

def rowTest := assembleRule TT.simplex hornCode
def resultAt := labels I TT.simplex lo xCoord yCoord simpleCode hornCode
def fixed := Expr.two .app (evaluate (assembleTerm 0) (TT.simplex 0) Triangle.hornTest)
  (atHorn displayTotal)

theorem fixedTyped (Γ : Env) : Judges Γ fixed (rowTest 0) := by
  have h : Judges Γ (assembleTerm 0) (assembleType 0) := assembleChecked.closed 0 Γ
  exact ((h.app (Triangle.shapeTyped Γ)).app (Triangle.hornTestTyped Γ)).app (sumHornTyped Γ)

def atShape := Expr.two .app (evaluate (evaluate (evaluate (assemble 0) (I 0) (TT.simplex 0))
  (lo 0) Triangle.row) Triangle.column Categories.simplicial) Triangle.hornTest

def shapeType := arr rowTest (arr fiberHorn (arr (stable simpleCode) (arr actualCut resultAt)))
theorem atShapeTyped (Γ : Env) :
    Judges Γ atShape (shapeType 0) := by
  have h : Judges Γ (assemble 0) (specification 0) := cutChecked.closed 0 Γ
  have w := (((h.app (.basic .interval)).app (Triangle.shapeTyped Γ)).app
    (.basic .lo)).app (Triangle.rowTyped Γ)
  exact ((w.app (Triangle.columnTyped Γ)).app (Categories.simplicialTyped Γ)).app (Triangle.hornTestTyped Γ)

def applied (p v : Expr) :=
  evaluate (evaluate atShape fixed (atHorn (useFibers p))) simpleOp (GluingHorn.LocalCut.inner v)

theorem appliedTyped {Γ : Env} {p v : Expr} (hp : Judges Γ p (relativePaths 0))
    (hv : Judges Γ v (GluingHorn.LocalCut.localUnary 0)) :
    Judges Γ (applied p v) (resultAt 0) := by
  have k := (GluingHorn.LocalCut.innerTyped hv).conv (GluingHorn.actualCutTyped Γ) GluingHorn.cutBeta
  exact ((((atShapeTyped Γ).app (fixedTyped Γ)).app (fiberHornTyped hp)).app
    (simpleTyped Γ)).app k

end RSTT.FlatParameters.Derivation.RelativeGluing
