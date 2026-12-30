import FlatParameters.RelativeInd

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! Pointwise path induction along an equivalence into a function type. -/

def boundary (a r f g : Form) := links a (app r f) (app r g)
def comparison (a t r f g : Form) :=
  pointwise a (const a t) (app r f) (app r g)

def pointArgs (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind (U 0) fun t => bind (U 0) fun x =>
  bind (arr x (arr a t)) fun r => bind (isEquiv x (arr a t) r) fun e =>
  bind (all x fun f => all x fun g => arr (boundary a r f g) (U 0)) fun m =>
  bind (all x fun g => three m g g (pointed a (app r g))) fun v =>
  bind x fun f => bind x (body a t x r e m v f)

def fromPath :=
  lam eqIndType fun k =>
  pointArgs lam fun a t x r e m v f g =>
    let d := lam x fun h => lam (atImage r g h) fun p =>
      three m h g (app (comparison a t r h g) p)
    two (six k x (arr a t) r e g d) (app v g) f

def pathType := pointArgs all fun a t _ r _ m _ f g =>
  all (atImage r g f) fun p => three m f g (app (comparison a t r f g) p)

theorem pathChecked : Every .empty (fromPath 0) (arr eqIndType pathType 0) :=
  validate (by unfold accepts; decide +kernel)

def pathOp := app fromPath eqInd
theorem pathReady : Every .empty (pathOp 0) (pathType 0) :=
  pathChecked.app eqIndChecked

end RSTT.FlatParameters.Derivation.Relative
