import FlatParameters.LineBridge
import FlatParameters.LineLabels

namespace RSTT.FlatParameters.Derivation.LineInduction
open TT TT.Form TT.Induction Disjunction
open SectionProduct (column product lifts sends eachColumn transformation mapRow liftAll)
open RelativeGluing (rows arrow familyMap graph)
open GluingHorn (mapTo)
open ProductLine (inputs output endMap acts passage compareRule bridge test)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

def one (i b e w : Form) := all (arrow i) fun a => all (arrow i) fun c =>
  all (familyMap i a c) fun h => arr (three w a c h)
    (arr (endMap a c h b) (arr (endMap a c h e) (acts i a c h)))
def oneType := ProductLine.args all fun i b e p r s l j =>
  arr (bridge i b e p r s l j) (one i b e (tag i p r s l j))
def oneBody := ProductLine.args lam fun i b e p r s l j =>
  lam (bridge i b e p r s l j) fun k =>
  lam (arrow i) fun a => lam (arrow i) fun c =>
  lam (familyMap i a c) fun h => lam (label i p r s l j a c h) fun z =>
    six k a c h (snd (snd z)) (fst z) (fst (snd z))
theorem oneBodyChecked : Every .empty (oneBody 0) (oneType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.LineInduction
