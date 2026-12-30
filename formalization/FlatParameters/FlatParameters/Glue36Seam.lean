import FlatParameters.Glue36Agreement

/-! At an arbitrary height, identify the actual lower slot of the gluing map with a fiber over the shifted point, including the path in that fiber. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace Seam
def rising (i b a : Form) := all i fun j => arr (app a b) (app a j)
def comparison (i f g r z : Form) :=
  all i fun j => eq (app f z) (two g j (two r j z))
def data (k : Disjunction.Binder)
    (t : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k i fun e => k (Relative.isSet i) fun s =>
  k (arrow i) fun a => k (arr (app a b) (app a e)) fun f =>
  k (shiftType i e a) fun g => k (compatible b a f g) fun c =>
  k (rising i b a) fun r => k (app a b) fun z => k (eq (two r b z) z) fun u =>
  k (comparison i f g r z) (t i b e s a f g c r z u)
def track (i g r z : Form) := lam i fun j => two g j (two r j z)
def piece (i b a f g c r z : Form) :=
  lam i fun j => seam i b a f g c j (two r j z)
def chosen (i b e a f g c r z u v : Form) :=
  Agreement.lift i b (app a b) (app a e) f (track i g r z)
    (two r b z) (app c (two r b z)) z u v
def rule := data all fun i b e _ a f g c r z u v =>
  Agreement.goal i b (piece i b a f g c r z) (chosen i b e a f g c r z u v)
def proof := lam Agreement.rule fun h => data lam fun i b e s a f g c r z u v =>
  let y := track i g r z
  let x := two r b z
  let p := app c x
  let α := six h i b s (app a b) (app a e) f
  let β := six α y x p z u v
  let d := Form.fiber (app a b) f (app y b)
  two β (piece i b a f g c r z) (refl (pair d x p))
def args := arr Agreement.rule rule
theorem proofChecked : Every .empty (proof 0) (args 0) :=
  validate (by unfold accepts; decide +kernel)
def op := Expr.two .app (proof 0) Agreement.op
theorem ready : Every .empty op (rule 0) := proofChecked.app Agreement.ready
end Seam

end RSTT.FlatParameters.Derivation.Glue36
