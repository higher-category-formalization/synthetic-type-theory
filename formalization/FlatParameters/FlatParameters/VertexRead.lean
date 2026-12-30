import FlatParameters.VertexCorner

namespace RSTT.FlatParameters.Derivation.Promotion.Vertices
open TT TT.Form TT.Induction Disjunction Horn Geometry Relative
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def inject :=
  lam GluingHorn.fe fun ext =>
  lam (U 0) fun a => lam (Geometry.op a) fun m => lam (domain a) fun d =>
  lam (pathSystem a m d) fun f => lam (pathSystem a m d) fun g =>
  lam (eq (read a m f) (read a m g)) fun p =>
    let Y := dependentSections (tri a m) (view a m d)
    let rows := lam a fun i => all a fun j => arr (ord m j i) (two d i j)
    five ext a rows f g (lam a fun i =>
      let col := lam a fun j => arr (ord m j i) (two d i j)
      five ext a col (app f i) (app g i) (lam a fun j =>
        five ext (ord m j i) (const (ord m j i) (two d i j)) (two f i j) (two g i j)
          (lam (ord m j i) fun q =>
            ap (lam Y fun z => app z (Horn.atPoint a m i j q)) p)))
def injectSpec := all (U 0) fun a => all (Geometry.op a) fun m => all (domain a) fun d =>
  all (pathSystem a m d) fun f => all (pathSystem a m d) fun g =>
  arr (eq (read a m f) (read a m g)) (eq f g)
def injectType := arr GluingHorn.fe injectSpec
theorem injectChecked : Every .empty (inject 0) (injectType 0) :=
  validate (by unfold accepts; decide +kernel)

def injectOp := Expr.two .app (inject 0) extProof.read
theorem injectReady : Every .empty injectOp (injectSpec 0) :=
  injectChecked.app GluingHorn.feTyped

end RSTT.FlatParameters.Derivation.Promotion.Vertices
