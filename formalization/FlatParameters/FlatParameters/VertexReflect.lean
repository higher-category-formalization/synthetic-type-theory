import FlatParameters.VertexRead

namespace RSTT.FlatParameters.Derivation.Promotion.Vertices
open TT TT.Form TT.Induction Disjunction Horn Geometry Relative
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def reflectArgs (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind a fun b => bind a fun e => bind (Geometry.op a) fun m =>
  bind (domain a) fun d => bind (inside a b e m d) fun h =>
  bind (pathSystem a m d) fun f => bind (pathSystem a m d) fun g =>
  bind (onHorn a b e m (Relative.equality a m (read a m f) (read a m g))) (k a b e m d h f g)

def cancelRim :=
  lam GluingHorn.fe fun ext => lam Diagonal.reflectType fun cancel => lam injectSpec fun unpack =>
  reflectArgs lam fun a b e m d h f g r =>
    let A := shape a b e m
    let B := tri a m
    let u := view a m d
    let j := lam A fst
    let x := dependentSections B u
    let z := reindex A j u
    let y := dependentSections A z
    let res := restrictTo A B j u
    let s := read a m f
    let t := read a m g
    let p := five ext A z (app res s) (app res t) r
    six unpack a m d f g (app (six cancel x y res h s t) p)
def cancelSpec := reflectArgs all fun _ _ _ _ _ _ f g _ => eq f g
def cancelRimType := arr GluingHorn.fe (arr Diagonal.reflectType (arr injectSpec cancelSpec))
theorem cancelRimChecked : Every .empty (cancelRim 0) (cancelRimType 0) :=
  validate (by unfold accepts; decide +kernel)

def cancelOp := Expr.two .app (evaluate (cancelRim 0) extProof.read
  (.two .app (Diagonal.reflect 0) (Relative.eqInd 0))) injectOp
theorem cancelReady : Every .empty cancelOp (cancelSpec 0) :=
  by
    have t := Diagonal.reflectChecked.app Relative.eqIndChecked
    have v := cancelRimChecked.app GluingHorn.feTyped
    exact (v.app t).app injectReady

end RSTT.FlatParameters.Derivation.Promotion.Vertices
