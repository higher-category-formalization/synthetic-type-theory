import FlatParameters.Glue36Check
import FlatParameters.Glue36Restore

/-! Use the marked replacement of the section when the lower predicate is inhabited. Path induction restores the original input section. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace Witness
def replaced (i b a r k p t : Form) :=
  arr (eq (app k b) b)
    (Form.sum (rows i (Recover.side i a b)) fun y => Form.prod (app p y) (eq (Recover.action i r k y) t))
def kept (i b a f g c k p t : Form) :=
  arr (eq (app k b) b) (Recover.conclusion i b a f g c k p t)
def rule := Recover.data all fun i b _ _ a f g c r _ _ k =>
  all (arr (rows i (Recover.side i a b)) (U 0)) fun p => all (rows i (Recover.row i a k)) fun t =>
    arr (replaced i b a r k p t) (kept i b a f g c k p t)
def proof := lam Restore.rule fun ext => lam Recover.rule fun test =>
  Recover.data lam fun i b e s a f g c r u v k =>
  let d := Recover.row i a k
  let x := Recover.side i a b
  lam (arr (rows i x) (U 0)) fun p =>
    let q := six (six test i b e s a f) g c r u v k
    let pieces := lam i fun j => lam (app d j) fun t =>
      seam i b (app a j) (app f j) (app g j) (app c j) (app k j) t
    let line := fun z => lam i fun j => two z j (app k j)
    let α := six ext i b x (Recover.side i a e) f d
    six α (GlueLift.zeros i b k) p (line g) pieces (line r) (app q p)
def args := arr Restore.rule (arr Recover.rule rule)
theorem proofChecked : Every .empty (proof 0) (args 0) :=
  RowCheck.checked (by unfold RowCheck.valid; decide +kernel)
def op := evaluate (proof 0) (Restore.proof 0) Recover.op
theorem ready : Every .empty op (rule 0) := (proofChecked.app Restore.proofChecked).app Recover.ready
end Witness

end RSTT.FlatParameters.Derivation.Glue36
