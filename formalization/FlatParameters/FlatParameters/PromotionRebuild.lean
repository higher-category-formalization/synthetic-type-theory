import FlatParameters.PromotionApply

/-! Reconstruction on a square from normalized horizontal transport and vertex detection. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Interpolation
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def rebuild (a b m v r d n q : Form) :=
  all (pathSystem a m d) fun z => arr (app q (Geometry.side a b v z))
    (eq (first a m r (interpolate a m n z)) z)
def preconditions (a b e m r v d n q : Form) :=
  arr (uniqueness a b m v r d q) (arr (accepted a b v d q n)
    (arr (detection a b e m d) (rebuild a b m v r d n q)))
def rule := lam transportType fun roll => lam applyType fun restore =>
  lam (U 0) fun a => lam a fun b => lam a fun e => lam (op a) fun m =>
  lam (reflexive a m) fun r => lam (lowerBound a b m) fun v =>
  lam (upperBound a e m) fun w => lam (pathRule a b e m r v w) fun paths =>
  lam (domain a) fun d => lam (horizontal a m d) fun n =>
  lam (stationaryAt a d r n) fun s => lam (arr (Extension.sideType a b d) (U 0)) fun q =>
  lam (uniqueness a b m v r d q) fun u => lam (accepted a b v d q n) fun l =>
  lam (detection a b e m d) fun vertices =>
  lam (pathSystem a m d) fun z => lam (app q (Geometry.side a b v z)) fun h =>
    let atZ := fun k => five (six k a b e m r v) w d n s z
    three (atZ restore) paths vertices (four (atZ roll) q u l h)
def atSquare (a b e m r v : Form) :=
  all (domain a) fun d => all (horizontal a m d) fun n =>
  arr (stationaryAt a d r n) (all (arr (Extension.sideType a b d) (U 0)) fun q =>
    preconditions a b e m r v d n q)
def ruleType := all (U 0) fun a => all a fun b => all a fun e => all (op a) fun m =>
  all (reflexive a m) fun r => all (lowerBound a b m) fun v =>
  all (upperBound a e m) fun w => arr (pathRule a b e m r v w) (atSquare a b e m r v)
def ruleInputs := arr transportType (arr applyType ruleType)

theorem ruleChecked : Every .empty (rule 0) (ruleInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def ruleOp := evaluate (rule 0) transportOp applyOp
theorem ruleReady : Every .empty ruleOp (ruleType 0) :=
  (ruleChecked.app transportReady).app applyReady

def onSquare := evaluate (evaluate (evaluate (evaluate ruleOp (I 0) (lo 0)) (hi 0) (meet 0))
  (same 0) (low 0)) (high 0) actual
theorem onSquareTyped (Γ : Env) : Judges Γ onSquare (atSquare I lo hi meet same low 0) := by
  have h : Judges Γ ruleOp (ruleType 0) := ruleReady.closed 0 Γ
  have l := (((h.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app (.basic .meet)
  have v := ((l.app (.basic .leSelf)).app (.basic .botLe)).app (.basic .leTop)
  exact v.app (pathTyped Γ)

end RSTT.FlatParameters.Derivation.Promotion.Interpolation
