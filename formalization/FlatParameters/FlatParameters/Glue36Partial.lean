import FlatParameters.Glue36Map

/-! Transport from height zero to an arbitrary height, and the two equations used by the gluing argument. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

def meetStart (i b m c v x : Form) :=
  chain 0 i b (two m b x) (two m x b) (back 0 i (two m b x) b (app v x)) (two c b x)
def rise (i b e m c v t a w : Form) := lam i fun x => lam (app a b) fun z =>
  move i b e a w b x (segment i m x) (meetStart i b m c v x) (app t x) z
def partialMove (a w : Form) := rise I lo hi (constant .meet) (constant .meetComm)
  (constant .botLe) (constant .leTop) a w
def climb (x a w u : Form) := partialMove (Transport35.vertical x a u) (forward x a w u)
def baseLaw (x a w : Form) := all x fun u => all (app (Transport35.vertical x a u) lo) fun z =>
  eq (two (climb x a w u) lo z) z
def throughLaw (x a w : Form) := all x fun u => all I fun i =>
  all (app (Transport35.vertical x a u) lo) fun z =>
    eq (two (incoming x a w) u z) (two (shift x a w u) i (two (climb x a w u) i z))

end RSTT.FlatParameters.Derivation.Glue36
