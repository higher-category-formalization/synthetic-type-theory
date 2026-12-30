import FlatParameters.Glue36Seam

/-! Retain the specified projection of the new lift while abstracting its equality component. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace Slot
def existsAt (a f y z q u : Form) := Form.sum (eq (app f z) y) fun d =>
  all q fun w => eq (app u w) (pair (Form.fiber a f y) z d)
def rule := Seam.data all fun i b _ _ a f g c r z _ _ =>
  all i fun j => existsAt (app a b) f (two g j (two r j z)) z (eq j b)
    (seam i b a f g c j (two r j z))
def proof := lam Seam.rule fun h =>
  Seam.data lam fun i b e s a f g c r z u v => lam i fun j =>
    let w := Seam.track i g r z
    let d := Agreement.correction b (app a b) (app a e) f w
      (two r b z) (app c (two r b z)) z u v j
    let t := app (six (six h i b e s a f) g c r z u v) j
    pair (existsAt (app a b) f (two g j (two r j z)) z (eq j b)
      (seam i b a f g c j (two r j z))) d t
def args := arr Seam.rule rule
theorem proofChecked : Every .empty (proof 0) (args 0) :=
  validate (by unfold accepts; decide +kernel)
def op := Expr.two .app (proof 0) Seam.op
theorem ready : Every .empty op (rule 0) := proofChecked.app Seam.ready
end Slot

end RSTT.FlatParameters.Derivation.Glue36
