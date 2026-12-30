import FlatParameters.TwoTriangles
import FlatParameters.Closed

/-! The actual three pushouts in TT.walking. The two triangles share
edge 01 of the first and edge 12 of the second. The long edges are
each compared to a map out of the unit type. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace Push
open TT.Form
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000

def unit := constant .unit
def walkingMap := Expr.two .app
  (evaluate (evaluate (evaluate
    (.two .app (shift 0 (trianglesTerm 0 0)) (.basic (.pushElim 0)))
    (.basic .interval) (TT.simplex 0)) (.basic .unit) (TT.edge01 0))
    (TT.edge12 0) (TT.diagonal 0)) (TT.collapse 0)

def diagrams (z : Form) :=
  all (arr TT.simplex z) fun u => all (arr TT.simplex z) fun v =>
  all (arr unit z) fun b => all (arr unit z) fun w =>
    arr (agreement I TT.edge01 TT.edge12 u v)
      (arr (agreement I TT.diagonal TT.collapse u b)
        (arr (agreement I TT.diagonal TT.collapse v w) (null TT.simplex z u)))

def test := all (U 0) fun z => arr (TT.rezk z) (diagrams z)

theorem shapeEq : shape I TT.edge01 TT.edge12 TT.diagonal TT.collapse 0 = TT.walking 0 := rfl

theorem walkingNullity (Γ : Env) : Judges Γ walkingMap (test 0) := by
  have e : Judges Γ (TT.simplex 0) (.univ 0) := closed (TT.checked 40 rfl) Γ
  have x : Judges Γ (TT.edge01 0) ((I 0).fn (TT.simplex 0)) := closed (TT.checked 65 rfl) Γ
  have y : Judges Γ (TT.edge12 0) ((I 0).fn (TT.simplex 0)) := closed (TT.checked 65 rfl) Γ
  have d : Judges Γ (TT.diagonal 0) ((I 0).fn (TT.simplex 0)) := closed (TT.checked 65 rfl) Γ
  have c : Judges Γ (TT.collapse 0) ((I 0).fn (unit 0)) := closed (TT.checked 30 rfl) Γ
  have f := (trianglesChecked.closed 0 Γ).app (.basic (.pushElim 0))
  have a := ((f.app (.basic .interval)).app e).app (.basic .unit)
  exact (((a.app x).app y).app d).app c

end Push
end RSTT.FlatParameters.Derivation
