import FlatParameters.EdgeScope

/-! The two comparison squares share the same arrow on the tagged triangle. -/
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
theorem hSort (Γ : Env) : Judges (env Γ) H (.univ 0) :=
  checkedHere (x:=tagged model fam sec 8) (t:=.univ 0) Γ (by unfold valid; decide +kernel)
theorem ySort (Γ : Env) : Judges (env Γ) Y (.univ 0) :=
  checkedHere (x:=terms model fam sec 8) (t:=.univ 0) Γ (by unfold valid; decide +kernel)
theorem zSort (Γ : Env) : Judges (env Γ) Z (.univ 0) :=
  checkedHere (x:=along model fam sec 8) (t:=.univ 0) Γ (by unfold valid; decide +kernel)
theorem uTyped (Γ : Env) : Judges (env Γ) u (D.fn H) :=
  checkedHere (x:=fromPath model fam sec 8) (t:=arr (side model fam sec) (tagged model fam sec) 8)
    Γ (by unfold valid; decide +kernel)
theorem vTyped (Γ : Env) : Judges (env Γ) v (Y.fn H) :=
  checkedHere (x:=includeMark model fam sec 8) (t:=arr (terms model fam sec) (tagged model fam sec) 8)
    Γ (by unfold valid; decide +kernel)
theorem wTyped (Γ : Env) : Judges (env Γ) w (Z.fn W) :=
  checkedHere (x:=pointMap model fam sec 8) (t:=arr (along model fam sec) (pointed model fam sec) 8)
    Γ (by unfold valid; decide +kernel)
theorem jTyped (Γ : Env) : Judges (env Γ) j (Y.fn Z) :=
  checkedHere (x:=delta model self fam sec 8) (t:=arr (terms model fam sec) (along model fam sec) 8)
    Γ (by unfold valid; decide +kernel)

end Outer

end RSTT.FlatParameters.Derivation.EdgeComposition
