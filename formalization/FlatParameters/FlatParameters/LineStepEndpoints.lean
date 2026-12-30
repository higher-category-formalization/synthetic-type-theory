import FlatParameters.LineEndpoints
import FlatParameters.LineReindex

namespace RSTT.FlatParameters.Derivation.LineInduction
open TT TT.Form TT.Induction Disjunction
open SectionProduct (column product lifts sends eachColumn transformation mapRow liftAll)
open RelativeGluing (rows arrow familyMap graph)
open GluingHorn (mapTo)
open ProductLine (inputs output endMap acts passage compareRule bridge test)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

def endRule (n : Nat) (i b e w : Form) := RelativeGluing.graph n all fun x a c h =>
  arr (good i w x a c h) (all (arr i x) fun u =>
    arr (endMap a c h (app u b)) (arr (endMap a c h (app u e))
      (endMap (level i x a) (level i x c) (pointMap i x a h) u)))
def endArgs (n : Nat) := all (U 0) fun i => all i fun b => all i fun e => all (goal i) fun w =>
  arr (one i b e w) (endRule n i b e w)
def endBody (n : Nat) := lam (U 0) fun i => lam i fun b => lam i fun e => lam (goal i) fun w =>
  lam (one i b e w) fun k => RelativeGluing.graph n lam fun x a c h =>
  lam (good i w x a c h) fun r => lam (arr i x) fun u =>
    four k (mapTo i a u) (mapTo i c u) (mapTo i h u) (app r u)
theorem endBodyTyped0 : Every .empty (endBody 0 0) (endArgs 0 0) :=
  validate (by unfold accepts; decide +kernel)

theorem endBodyTyped1 : Every .empty (endBody 1 0) (endArgs 1 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.LineInduction
