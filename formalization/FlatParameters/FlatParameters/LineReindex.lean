import FlatParameters.LineGrouping

namespace RSTT.FlatParameters.Derivation.LineInduction
open TT TT.Form TT.Induction Disjunction
open SectionProduct (column product lifts sends eachColumn transformation mapRow liftAll)
open RelativeGluing (rows arrow familyMap graph)
open GluingHorn (mapTo)
open ProductLine (inputs output endMap acts passage compareRule bridge test)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

def level (i x a : Form) := lam (arr i x) fun u => all i fun j => app a (app u j)
def pointMap (i x a f : Form) := lam (arr i x) fun u =>
  lam (all i fun j => app a (app u j)) fun z => lam i fun j => two f (app u j) (app z j)
def good (i w x a b f : Form) := all (arr i x) fun u =>
  three w (mapTo i a u) (mapTo i b u) (mapTo i f u)
def finish (i w x a b f : Form) :=
  good i w (arr i x) (level i x a) (level i x b) (pointMap i x a f)
def stage (n : Nat) (i w : Form) := RelativeGluing.graph n all fun x a b f =>
  arr (good i w x a b f) (finish i w x a b f)
def stageType (n : Nat) := all (U 0) fun i => all (goal i) fun w => arr (close i w) (stage n i w)
def grid (i a g : Form) := lam i fun u => mapTo i a (app g u)
def stageBody (n : Nat) := lam (U 0) fun i => lam (goal i) fun w =>
  lam (close i w) fun c => RelativeGluing.graph n lam fun x a b f =>
  lam (good i w x a b f) fun h => lam (arr i (arr i x)) fun g =>
    five c i (grid i a g) (grid i b g) (grid i f g) (lam i fun j => app h (column i g j))
theorem stageBodyTyped0 : Every .empty (stageBody 0 0) (stageType 0 0) :=
  validate (by unfold accepts; decide +kernel)

theorem stageBodyTyped1 : Every .empty (stageBody 1 0) (stageType 1 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.LineInduction
