import FlatParameters.MatchingOpen

/-! Type the four vertical and the horizontal maps separately in the open interval context. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

theorem uTyped (Γ : Env) : Judges (env Γ) u (D.fn B) :=
  checkedHere (x:=mark model fam sec 8)
    (t:=arr (standard model fam sec) (tagged model fam sec) 8) Γ
    (by unfold valid; decide +kernel)

theorem vTyped (Γ : Env) : Judges (env Γ) v (X.fn B) :=
  checkedHere (x:=taggedMap model fam sec 8)
    (t:=arr (sectionsOf model fam sec) (tagged model fam sec) 8) Γ
    (by unfold valid; decide +kernel)

theorem wTyped (Γ : Env) : Judges (env Γ) w (Z.fn W) :=
  checkedHere (x:=pointedMap model fam sec 8)
    (t:=arr (alongLine model fam sec) (pointed model fam sec) 8) Γ
    (by unfold valid; decide +kernel)

theorem rTyped (Γ : Env) : Judges (env Γ) r (X.fn Z) :=
  checkedHere (x:=restrict model self fam sec 8)
    (t:=arr (sectionsOf model fam sec) (alongLine model fam sec) 8) Γ
    (by unfold valid; decide +kernel)

theorem qTyped (Γ : Env) : Judges (env Γ) q (B.fn W) :=
  checkedHere (x:=readAt model self fam sec 8)
    (t:=arr (tagged model fam sec) (pointed model fam sec) 8) Γ
    (by unfold valid; decide +kernel)

end RSTT.FlatParameters.Derivation.Matching
