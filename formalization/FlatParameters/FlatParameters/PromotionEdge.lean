import FlatParameters.PromotionSelect

namespace RSTT.FlatParameters.Derivation.Promotion.Geometry
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 24000
set_option maxHeartbeats 4700000

def atBoundary := inputs all fun i b m v r h d t _ =>
  let a := two d b b
  let g := edge i (diagonal i d)
  let k := eval i (bottom i b d) b
  let l := eval i (diagonal i d) b
  let f := canonical i b d v t
  all a fun x => all g fun w => all (eq (app k (app f x)) (app l w)) fun p =>
    eq (app (restrict i b m v r h d) (realize i m t w)) (frame i b d (app f x) w p)

theorem atBoundaryTyped : Every .empty (atBoundary 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Promotion.Geometry
