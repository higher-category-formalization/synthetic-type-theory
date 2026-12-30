import FlatParameters.EdgeSecond

/-! Read the common endpoint and its distinguished equality on the marked side. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

namespace Outer
open ShortEdges (Frame applyFrame)
open Promotion

open Matching (model fam sec self)
theorem qTyped (Γ : Env) : Judges (env Γ) q (H.fn W) :=
  checkedHere (x:=readAt Matching.transportBody model self fam sec 8)
    (t:=arr (tagged model fam sec) (pointed model fam sec) 8)
    Γ (by unfold valid; decide +kernel)
theorem secondTyped (Γ : Env) : Judges (env Γ) secondOp (Matching.commutes Y v w j q) :=
  (secondReady Γ).conv (Matching.commutesSort (ySort Γ) (wSort Γ)
    (vTyped Γ) (wTyped Γ) (jTyped Γ) (qTyped Γ)) secondBeta

end Outer

end RSTT.FlatParameters.Derivation.EdgeComposition
