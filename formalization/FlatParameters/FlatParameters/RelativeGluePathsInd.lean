import FlatParameters.LimitProduct

/-! Pointwise path induction along an equivalence into a dependent
product. First perform induction on the equality of the images, then
descend the motive along dependent function extensionality. -/

namespace RSTT.FlatParameters.Derivation.PathRestriction
open TT TT.Form TT.Induction Disjunction Horn
open Relative (eqIndType eqInd eqIndChecked strong strongChecked)
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

def sections (a d : Form) := all a (app d)
def inputs (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind (arr a (U 0)) fun d => bind (U 0) fun x =>
  bind (arr x (sections a d)) fun r => bind (isEquiv x (sections a d) r) fun e =>
  bind (all x fun f => all x fun g => arr (Relative.boundary a r f g) (U 0)) fun m =>
  bind (all x fun g => three m g g (Relative.pointed a (app r g))) fun v =>
  bind x fun f => bind x (body a d x r e m v f)

def fromImage :=
  lam eqIndType fun k => lam strong fun h => lam Seam.descentType fun b =>
  inputs lam fun a d x r e m v f g =>
    let ev := fun z => Relative.pointwise a d (app r z) (app r g)
    let pred := lam x fun z => lam (Relative.atImage r g z) fun p => three m z g (app (ev z) p)
    let lift := two (six k x (sections a d) r e g pred) (app v g) f
    let ext := four h a d (app r f) (app r g)
    six b (Relative.atImage r g f) (Relative.boundary a r f g) (ev f) ext (two m f g) lift

def inductionType := inputs all fun a _ _ r _ m _ f g =>
  all (Relative.boundary a r f g) (three m f g)
def principles := arr eqIndType (arr strong (arr Seam.descentType inductionType))
theorem fromImageChecked : Every .empty (fromImage 0) (principles 0) :=
  validate (by unfold accepts; decide +kernel)

def inductionOp := Expr.two .app (evaluate (fromImage 0) (eqInd 0) strongProof.read) (Seam.descent 0)
theorem inductionReady : Every .empty inductionOp (inductionType 0) :=
  ((fromImageChecked.app eqIndChecked).app strongChecked).app Seam.descentChecked

end RSTT.FlatParameters.Derivation.PathRestriction
