import FlatParameters.EdgeOuterMaps

/-! Two ways to read the path over the shared vertex. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

namespace Outer
open ShortEdges (Frame applyFrame)
open Promotion

open Matching (liftPathType moving destination transportType endpoint)
def readAt (k : Form) (d : Frame) (r a x : Form) := lam (tagged d a x) fun z =>
  pair (pointed d a x) (destination d (fst z) r)
    (moving k d r (edge d a) (edge d x) (fst z) (app (snd z) d.b))
def readFixed (k : Form) (d : Frame) (r a x : Form) := lam (side d a x) fun z =>
  pair (pointed d a x) (destination d (fst z) r)
    (moving k d r (edge d a) (edge d x) (fst z) (ap (endpoint d (edge d a)) (snd z)))

end Outer

end RSTT.FlatParameters.Derivation.EdgeComposition
