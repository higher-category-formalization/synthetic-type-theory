import FlatParameters.PromotionSelected

/-! A line with choices of lifts and propositional start and constant-line equations. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Corners.Trace
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5200000

def actualType :=
  all (arr I (U 0)) fun u => arr (Diagonal.required I lo hi meet u)
    (all (lifts I lo u) fun v => arr (initialValue I lo u v)
    (arr (constantValue I lo u v) (all (app u lo) fun x =>
      eq (viaEndpoints I lo hi lines beginProof endProof u v x)
        (lam I (app (two v (ident I) x))))))

def actual :=
  let s := evaluate (intervalArgs (compareOp 0)) (lines 0) (beginProof 0)
  evaluate s (endProof 0) assembled

theorem actualTyped (Γ : Env) : Judges Γ actual (actualType 0) := by
  have h : Judges Γ (compareOp 0) (comparisonType 0) := compareReady.closed 0 Γ
  have k := ((((h.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app (.basic .meet)).app
    (.basic .intervalSet)
  have v : Judges Γ (lines 0) (op I 0) := ofOld (g:=[]) (TT.checked 75 rfl) Extends.empty
  exact (((k.app v).app (upTyped Γ)).app (downTyped Γ)).app (segmentsTyped Γ)

end RSTT.FlatParameters.Derivation.Promotion.Corners.Trace
