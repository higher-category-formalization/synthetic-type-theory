import FlatParameters.RelativePaths

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! Pass from a pointwise path on the boundary to a path of functions.
The inverse computation law of happly transports the entire motive. -/

def fromHom :=
  lam strong fun d => lam pathType fun k => lam Seam.descentType fun b =>
  pointArgs lam fun a t x r e m v f g =>
    let u := comparison a t r f g
    let s := four d a (const a t) (app r f) (app r g)
    let i := three (six k a t x r e m) v f g
    six b (atImage r g f) (boundary a r f g) u s (two m f g) i

def homType := pointArgs all fun a _ _ r _ m _ f g =>
  all (boundary a r f g) (three m f g)
def homInputs := arr strong (arr pathType (arr Seam.descentType homType))

theorem homChecked : Every .empty (fromHom 0) (homInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def homOp := Expr.two .app (evaluate (fromHom 0) strongProof.read (pathOp 0)) (Seam.descent 0)
theorem homReady : Every .empty homOp (homType 0) :=
  ((homChecked.app strongChecked).app pathReady).app Seam.descentChecked

end RSTT.FlatParameters.Derivation.Relative
