import FlatParameters.LineBundle

namespace RSTT.FlatParameters.Derivation.ProductLine
open TT TT.Form TT.Induction Disjunction
open SectionProduct (column product lifts sends eachColumn transformation mapRow liftAll)
open RelativeGluing (rows arrow)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

open RelativeGluing (familyMap)
def args (k : Disjunction.Binder)
    (u : Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k i fun e => k (GlueLift.mapType i) fun p =>
  k test fun r => k test fun s => k (GlueLift.pred i) fun l => k (GlueLift.pred i) (u i b e p r s l)

def bridge (i b e p r s l j : Form) :=
  all (arrow i) fun a => all (arrow i) fun c => all (familyMap i a c) fun h =>
  arr (GlueLift.preserves i a h (app p a) (app p c))
  (arr (output i r s l j a) (arr (output i r s l j c)
  (arr (endMap a c h b) (arr (endMap a c h e) (acts i a c h)))))
def bridgeType := args all fun i b e p r s l j =>
  arr (shortRule i b e p r s l j) (bridge i b e p r s l j)
def bridgeBody := args lam fun i b e p r s l j =>
  lam (shortRule i b e p r s l j) fun q =>
  lam (arrow i) fun a => lam (arrow i) fun c => lam (familyMap i a c) fun h =>
  lam (GlueLift.preserves i a h (app p a) (app p c)) fun u =>
  lam (output i r s l j a) fun v => lam (output i r s l j c) fun w =>
  lam (endMap a c h b) fun x => lam (endMap a c h e) fun y =>
    let t := Form.prod (app j a) (app j c)
    let m := pair (Form.prod (endMap a c h e) t) y (pair t (snd v) (snd w))
    let n := ends b e j a c h
    let z := pair (Form.prod (lineData i r s l c) n) (fst w) (pair n x m)
    five q a c h u (pair (needed i b e r s l j a c h) (fst v) z)
theorem bridgeBodyChecked : Every .empty (bridgeBody 0) (bridgeType 0) :=
  validate (by unfold accepts; decide +kernel)



end RSTT.FlatParameters.Derivation.ProductLine
