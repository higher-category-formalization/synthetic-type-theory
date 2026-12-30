import FlatParameters.LineResult
import FlatParameters.PowerStep
import FlatParameters.MarkedSubGraph

namespace RSTT.FlatParameters.Derivation.LineInduction
open TT TT.Form TT.Induction Disjunction
open SectionProduct (column product lifts sends eachColumn transformation mapRow liftAll)
open RelativeGluing (rows arrow familyMap graph)
open GluingHorn (mapTo)
open ProductLine (inputs output endMap acts passage compareRule bridge test)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

def goal (i : Form) := all (arrow i) fun a => all (arrow i) fun b => arr (familyMap i a b) (U 0)
def label (i p r s l j a b h : Form) :=
  Form.prod (output i r s l j a) (Form.prod (output i r s l j b)
    (GlueLift.preserves i a h (app p a) (app p b)))
def tag (i p r s l j : Form) := lam (arrow i) fun a => lam (arrow i) fun b =>
  lam (familyMap i a b) (label i p r s l j a b)
def kinds (k : Disjunction.Binder)
    (u : Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k (GlueLift.mapType i) fun p => k test fun r => k test fun s =>
    k (GlueLift.pred i) fun l => k (GlueLift.pred i) (u i p r s l)

def parts (i r s l j t d : Form) := all t fun x => output i r s l j (column i d x)
def groupType := kinds all fun i _ r s l j =>
  all (U 0) fun t => all (arr i (arrow t)) fun d =>
    arr (parts i r s l j t d) (inputs i r s l j t d)
def group := kinds lam fun i _ r s l j =>
  lam (U 0) fun t => lam (arr i (arrow t)) fun d =>
    lam (parts i r s l j t d) fun h =>
      let z := lam t fun x => fst (fst (app h x))
      let v := lam t fun x => fst (snd (fst (app h x)))
      let m := lam t fun x => snd (snd (fst (app h x)))
      let k := lam t fun x => snd (app h x)
      let a := Form.prod (liftAll i t l d) (liftAll i t j d)
      let b := Form.prod (ProductLine.component i s t d) a
      pair (inputs i r s l j t d) z (pair b v (pair a m k))
theorem groupChecked : Every .empty (group 0) (groupType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.LineInduction
