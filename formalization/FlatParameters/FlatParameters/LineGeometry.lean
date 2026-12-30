import FlatParameters.SectionProducts
import FlatParameters.ShortFinish

namespace RSTT.FlatParameters.Derivation.ProductLine
open TT TT.Form TT.Induction Disjunction
open SectionProduct (column product lifts sends eachColumn transformation mapRow liftAll)
open RelativeGluing (rows arrow)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

def test := arr (U 0) (U 0)
def closedAt (p : Form) := all (U 0) fun t => all (arrow t) fun d =>
  arr (all t fun u => app p (app d u)) (app p (all t (app d)))
def along (i b r q : Form) := lam (arrow i) fun d => app q (lam b fun z => app d (app r z))
def same (b q : Form) := lam (U 0) fun a => app q (lam b fun _ => a)
def indexed (b q : Form) := all (U 0) fun t => all (arr b (arrow t)) fun d =>
  arr (all t fun u => app q (column b d u)) (app q (product b t d))
def varyType := all (U 0) fun b => all (GlueLift.pred b) fun q =>
  arr (indexed b q) (closedAt (same b q))
def vary := lam (U 0) fun b => lam (GlueLift.pred b) fun q => lam (indexed b q) fun h =>
  lam (U 0) fun t => lam (arrow t) fun d =>
  lam (all t fun u => app (same b q) (app d u)) fun e =>
    three h t (lam b fun _ => d) e
def pullType := all (U 0) fun b => all (GlueLift.pred b) fun q =>
  arr (indexed b q) (all (U 0) fun i => all (arr b i) fun r =>
    all (U 0) fun t => all (arr i (arrow t)) fun d =>
      arr (liftAll i t (along i b r q) d) (app (along i b r q) (product i t d)))
def pull := lam (U 0) fun b => lam (GlueLift.pred b) fun q => lam (indexed b q) fun h =>
  lam (U 0) fun i => lam (arr b i) fun r => lam (U 0) fun t => lam (arr i (arrow t)) fun d =>
    lam (liftAll i t (along i b r q) d) fun e => three h t (lam b fun z => app d (app r z)) e
theorem varyChecked : Every .empty (vary 0) (varyType 0) :=
  validate (by unfold accepts; decide +kernel)

theorem pullChecked : Every .empty (pull 0) (pullType 0) :=
  validate (by unfold accepts; decide +kernel)



end RSTT.FlatParameters.Derivation.ProductLine
