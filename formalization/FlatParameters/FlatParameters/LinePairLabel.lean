import FlatParameters.LineOneSide

namespace RSTT.FlatParameters.Derivation.LineInduction
open TT TT.Form TT.Induction Disjunction
open SectionProduct (column product lifts sends eachColumn transformation mapRow liftAll)
open RelativeGluing (rows arrow familyMap graph)
open GluingHorn (mapTo)
open ProductLine (inputs output endMap acts passage compareRule bridge test)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

def labelArgs (i : Form) (k : Disjunction.Binder) (z : Form → Form → Form → Form) :=
  k (arrow i) fun a => k (arrow i) fun b => k (familyMap i a b) (z a b)
def construct (i p r s l j : Form) := labelArgs i all fun a b g =>
  arr (output i r s l j a) (arr (output i r s l j b)
    (arr (GlueLift.preserves i a g (app p a) (app p b)) (three (tag i p r s l j) a b g)))
def constructType := kinds all construct
def constructorOp := kinds lam fun i p r s l j => labelArgs i lam fun a b g =>
  lam (output i r s l j a) fun t => lam (output i r s l j b) fun v =>
  lam (GlueLift.preserves i a g (app p a) (app p b)) fun h =>
  pair (label i p r s l j a b g) t
    (pair (Form.prod (output i r s l j b) (GlueLift.preserves i a g (app p a) (app p b))) v h)
theorem constructorOpChecked : Every .empty (constructorOp 0) (constructType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.LineInduction
