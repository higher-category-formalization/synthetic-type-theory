import FlatParameters.ArrowPoint

namespace RSTT.FlatParameters.Derivation.ArrowIdentity
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (specialize)
open RelativeGluing (glued)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000


namespace Over
open VerticalTransport.Open
open MarkedRows.Variables (valid checkOpen)
def labels := app m D
def takePoint := lam VerticalTransport.Open.choice fun s =>
  lam (VerticalTransport.compare b e A C H s) fun v =>
  lam (ArrowIdentity.point i b e) fun p => six p A C H labels s v
def obligation (s : Form) := arr (ArrowIdentity.point i b e) (eq (packed b e A C H s) (record A C H))
def takeType := all VerticalTransport.Open.choice fun s =>
  arr (VerticalTransport.compare b e A C H s) (obligation s)
theorem takeReady : Every VerticalTransport.Open.point.env (takePoint 19) (takeType 19) :=
  checkOpen (σ:=VerticalTransport.Open.point) (by unfold valid; decide +kernel)

end Over

end RSTT.FlatParameters.Derivation.ArrowIdentity
