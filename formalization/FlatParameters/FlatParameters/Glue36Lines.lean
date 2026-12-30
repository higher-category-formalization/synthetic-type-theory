import FlatParameters.Glue36Partial

/-! The vertical comparison acts on the two moving boundaries of a square. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

def row (x a v k : Form) := lam I fun i => app a (pair (product x I) (app v i) (app k i))
def floor (x a v j : Form) := lam I fun i => app a (pair (product x I) (app v i) j)
def pushUp (i p v k t : Form) := lam i fun z => three p (app v z) (app k z) (app t z)
def shiftLaw (x a w : Form) := all (arr I x) fun v => all (arr I I) fun k =>
  all (rows I (row x a v k)) fun t => arr (two P (row x a v k) t)
    (two P (floor x a v hi) (pushUp I (lam x (shift x a w)) v k t))
def climbLaw (x a w : Form) := all (arr I x) fun v => all (arr I I) fun k =>
  all (rows I (floor x a v lo)) fun t => arr (two P (floor x a v lo) t)
    (two P (row x a v k) (pushUp I (lam x (climb x a w)) v k t))

end RSTT.FlatParameters.Derivation.Glue36
