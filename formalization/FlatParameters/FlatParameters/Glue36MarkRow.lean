import FlatParameters.Glue36Check
import FlatParameters.Glue36Visible
import FlatParameters.MarkedFinish

/-! The two marking tests imply the local-edge predicate on a glued row. The top and bottom families only enter through their simpliciality. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace MarkRow
open RelativeGluing (atEach glueAt)
open GlueLift (zeros mapType)
def localRow (i b e a f g c k m t : Form) :=
  two m (glueAt i (Recover.side i a b) (Recover.side i a e) f (zeros i b k))
    (Visible.image i b e a f g c k t)
def data (l : Disjunction.Binder) (i b e a : Form)
    (z : Form → Form → Form → Form → Form → Form) :=
  l (mapType i) fun m => l (arr (U 0) (U 0)) fun h => l (MarkedRows.marked i b m h) fun test =>
  l (atEach i h (Recover.side i a b)) fun d => l (atEach i h (Recover.side i a e)) (z m h test d)
def rule := Recover.data all fun i b e _ a f g c r _ _ k =>
  data all i b e a fun m _ _ _ _ =>
  all (rows i (Recover.row i a k)) fun t =>
    arr (two m (Recover.side i a e) (Recover.action i g k t))
      (arr (Witness.replaced i b a r k (app m (Recover.side i a b)) t)
        (localRow i b e a f g c k m t))
def proof := lam Witness.rule fun replace => lam Visible.rule fun pairTest =>
  Recover.data lam fun i b e s a f g c r u v k => data lam i b e a fun m _ test d l =>
  let x := Recover.side i a b
  let y := Recover.side i a e
  lam (rows i (Recover.row i a k)) fun t =>
  lam (two m y (Recover.action i g k t)) fun top =>
  lam (Witness.replaced i b a r k (app m x) t) fun bot =>
    let z := six (six replace i b e s a f) g c r u v k
    let p := three z (app m x) t bot
    let q := six (six pairTest i b e a f g) c k m t top p
    let w := five test k x y f (Visible.image i b e a f g c k t)
    three w d l q
def args := arr Witness.rule (arr Visible.rule rule)
theorem proofChecked : Every .empty (proof 0) (args 0) :=
  RowCheck.checked (by unfold RowCheck.valid; decide +kernel)
def op := evaluate (proof 0) Witness.op (Visible.proof 0)
theorem ready : Every .empty op (rule 0) := (proofChecked.app Witness.ready).app Visible.proofChecked
end MarkRow

end RSTT.FlatParameters.Derivation.Glue36
