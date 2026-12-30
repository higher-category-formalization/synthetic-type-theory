import FlatParameters.VertexExtension

namespace RSTT.FlatParameters.Derivation.Promotion.Vertices
open TT TT.Form TT.Induction Disjunction Horn Geometry Relative
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def square (a d : Form) := all a fun i => all a fun j => two d i j
def view (a m f : Form) := lam (tri a m) fun z => two f (fst z) (fst (snd z))
def inside (a b e m d : Form) :=
  locality (shape a b e m) (tri a m) (lam (shape a b e m) fst) (view a m d)
def difference (a f g : Form) := lam a fun i => lam a fun j => eq (two f i j) (two g i j)
def onShape (a b e m w : Form) := lam (shape a b e m) fun z =>
  three w (fst (fst z)) (fst (snd (fst z))) (snd z)
def traceAt (a b e m f g w : Form) :=
  let t := tri a m
  let h := shape a b e m
  extension h t (lam h fst) (view a m f) (view a m g) (onShape a b e m w)

def gridArgs (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind a fun b => bind a fun e => bind (Geometry.op a) fun m =>
  bind (domain a) fun d => bind (inside a b e m d) fun h =>
  bind (square a d) fun f => bind (square a d) fun g =>
  bind (lines a b e (difference a f g)) (k a b e m d h f g)
def extendGrid :=
  lam typed fun v =>
    gridArgs lam fun a b e m d h f g w =>
      let y := shape a b e m
      two (six v y (tri a m) (lam y fst) (view a m d) h (view a m f)) (view a m g) (onShape a b e m w)
def traceSpec := gridArgs all fun a b e m _ _ f g w => traceAt a b e m f g w
def extendGridType := arr typed traceSpec
theorem extendGridChecked : Every .empty (extendGrid 0) (extendGridType 0) :=
  validate (by unfold accepts; decide +kernel)

def traceProof := Expr.two .app (extendGrid 0) liftOp
theorem traceProofTyped : Every .empty traceProof (traceSpec 0) :=
  extendGridChecked.app liftReady
end RSTT.FlatParameters.Derivation.Promotion.Vertices
