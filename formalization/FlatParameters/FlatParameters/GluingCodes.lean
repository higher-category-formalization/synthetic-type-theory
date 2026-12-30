import FlatParameters.GluingAssembleAt
import FlatParameters.GluingDecode

/-! Specialize the large code type to Cat. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 28000
set_option maxHeartbeats 5500000

def onCodes := all (U 1) fun x => all (arr x (U 0)) fun o =>
  arr (simpleEach x o simpleCode) (arr (onAny TT.simplex x o hornCode)
    (decoded I TT.simplex lo xCoord yCoord segalCode hornCode x o))

def useDecode := evaluate (evaluate (evaluate (evaluate (decode 0) (I 0) (TT.simplex 0))
  (lo 0) Triangle.row) Triangle.column Realization.segalCode) Categories.simplicial Triangle.hornTest
theorem useDecodeTyped (Γ : Env) :
    Judges Γ useDecode (arr actualTest onCodes 0) := by
  have h : Judges Γ (decode 0) (instruction 0) := decodeChecked.closed 0 Γ
  have w := (((h.app (.basic .interval)).app (Triangle.shapeTyped Γ)).app
    (.basic .lo)).app (Triangle.rowTyped Γ)
  exact (((w.app (Triangle.columnTyped Γ)).app (Realization.codeTyped Γ)).app
    (Categories.simplicialTyped Γ)).app (Triangle.hornTestTyped Γ)

def atCodes (v : Expr) := Expr.two .app useDecode (assembleOp v)
theorem atCodesTyped {Γ : Env} {v : Expr} (hv : Judges Γ v (unary 0)) :
    Judges Γ (atCodes v) (onCodes 0) := (useDecodeTyped Γ).app (assembleTyped hv)

end RSTT.FlatParameters.Derivation.GluingHorn
