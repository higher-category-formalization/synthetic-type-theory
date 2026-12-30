import FlatParameters.PromotionLocalSide

namespace RSTT.FlatParameters.Derivation.Promotion.Vertices
open TT TT.Form TT.Induction Disjunction Horn Geometry Relative
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000
def depComparison (a t r f g : Form) :=
  pointwise a t (app r f) (app r g)

def dependentPointArgs (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind (arr a (U 0)) fun t => bind (U 0) fun x =>
  bind (arr x (all a (app t))) fun r => bind (isEquiv x (all a (app t)) r) fun e =>
  bind (all x fun f => all x fun g => arr (boundary a r f g) (U 0)) fun m =>
  bind (all x fun g => three m g g (Relative.pointed a (app r g))) fun v =>
  bind x fun f => bind x (body a t x r e m v f)

def dependentFromPath :=
  lam eqIndType fun k =>
  dependentPointArgs lam fun a t x r e m v f g =>
    let d := lam x fun h => lam (Relative.atImage r g h) fun p =>
      three m h g (app (depComparison a t r h g) p)
    two (six k x (all a (app t)) r e g d) (app v g) f

def dependentPathType := dependentPointArgs all fun a t _ r _ m _ f g =>
  all (Relative.atImage r g f) fun p => three m f g (app (depComparison a t r f g) p)

theorem dependentPathChecked : Every .empty (dependentFromPath 0) (arr eqIndType dependentPathType 0) :=
  validate (by unfold accepts; decide +kernel)

def dependentPathOp := app dependentFromPath eqInd
theorem dependentPathReady : Every .empty (dependentPathOp 0) (dependentPathType 0) :=
  dependentPathChecked.app eqIndChecked

def dependentFromHom :=
  lam strong fun d => lam dependentPathType fun k => lam Seam.descentType fun b =>
  dependentPointArgs lam fun a t x r e m v f g =>
    let u := depComparison a t r f g
    let s := four d a t (app r f) (app r g)
    let i := three (six k a t x r e m) v f g
    six b (Relative.atImage r g f) (boundary a r f g) u s (two m f g) i

def dependentHomType := dependentPointArgs all fun a _ _ r _ m _ f g =>
  all (boundary a r f g) (three m f g)
def dependentHomInputs := arr strong (arr dependentPathType (arr Seam.descentType dependentHomType))

theorem dependentHomChecked : Every .empty (dependentFromHom 0) (dependentHomInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def dependentHomOp := Expr.two .app (evaluate (dependentFromHom 0) strongProof.read (dependentPathOp 0)) (Seam.descent 0)
theorem dependentHomReady : Every .empty dependentHomOp (dependentHomType 0) :=
  ((dependentHomChecked.app strongChecked).app dependentPathReady).app Seam.descentChecked

end RSTT.FlatParameters.Derivation.Promotion.Vertices
