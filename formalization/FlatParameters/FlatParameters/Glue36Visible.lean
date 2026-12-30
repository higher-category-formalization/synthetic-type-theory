import FlatParameters.Glue36Check
import FlatParameters.Glue36Witness

/-! Read both markings directly from the gluing map at a moving point. The comparison concerns the whole fiber, with its path component. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace Visible
open GlueLift (zeros mapType decoration)
open Witness (kept)
def output (i b e a f g c k : Form) := lam i fun j =>
  app (insert i b e (app a j) (app f j) (app g j) (app c j)) (app k j)
def image (i b e a f g c k t : Form) := GlueLift.project i (output i b e a f g c k) t
def marked (i b e a f g c k m t : Form) :=
  decoration i b (Recover.side i a b) f (app m (Recover.side i a b)) (app m (Recover.side i a e))
    (zeros i b k) (image i b e a f g c k t)
def data (l : Disjunction.Binder)
    (z : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  l (U 0) fun i => l i fun b => l i fun e => l (arr i (arrow i)) fun a =>
  l (familyMap i (Recover.side i a b) (Recover.side i a e)) fun f => l (Recover.shifts i e a) fun g =>
  l (Recover.accord i b a f g) fun c => l (arr i i) fun k => l (mapType i) fun m =>
  l (rows i (Recover.row i a k)) (z i b e a f g c k m)
def rule := data all fun i b e a f g c k m t =>
  arr (two m (Recover.side i a e) (Recover.action i g k t))
    (arr (kept i b a f g c k (app m (Recover.side i a b)) t) (marked i b e a f g c k m t))
def proof := data lam fun i b e a f g c k m t =>
  let first := two m (Recover.side i a e) (Recover.action i g k t)
  let second := kept i b a f g c k (app m (Recover.side i a b)) t
  lam first fun p => lam second fun q => pair (Form.prod first second) p q
theorem proofChecked : Every .empty (proof 0) (rule 0) :=
  RowCheck.checked (by unfold RowCheck.valid; decide +kernel)
end Visible

end RSTT.FlatParameters.Derivation.Glue36
