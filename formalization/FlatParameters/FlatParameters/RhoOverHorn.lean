import FlatParameters.RhoAssemble

/-! Evaluate the comparison over the ordinary horn of a base triangle. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Pullback

namespace Frame
def carrier (d : Frame) (x : Form) := arr d.delta x
def familyAt (d : Frame) (a f : Form) := lam d.i fun u => lam d.i fun v =>
  lam (ord d.m v u) fun w => app a (app f (d.atCoord u v w))
def input (d : Frame) (k x a : Form) := lam (d.carrier x) fun f =>
  let z := d.familyAt a f
  Faces.rim d.i d.b d.low d.refl z (d.marked k a f)
def output (d : Frame) (x a : Form) :=
  compose (d.carrier x) (d.display x a) (d.restriction x)
def matchAt (d : Frame) (k j x a : Form) :=
  lam (d.carrier x) (d.operation k j x a)
end Frame
def equivalent (b p q k : Form) :=
  all b fun f => isEquiv (app p f) (app q f) (app k f)

end Pullback
end RSTT.FlatParameters.Derivation.Promotion.Rho
