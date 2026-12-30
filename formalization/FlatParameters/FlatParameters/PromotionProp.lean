import FlatParameters.PromotionLabels

/-! The local predicate and the chosen edge with its starting path are both propositions. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Extension
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 27000
set_option maxHeartbeats 5300000

open Corners.Trace
open Corners.Trace.Rows (D H A)

def propProof := Expr.two .app (LocalSelection.raw Selection.localProof) (A 2)

theorem propBeta : Conv (LocalSelection.onEdge A 2) (mark 2) :=
  .bind (.refl _) (.bind (.symm .beta) (.bind (.symm .beta) (.refl _)))

def genericMark := propAt (free 0) (free 1) (free 8) (free 10)
theorem markChecked : Every testScope.env (genericMark 11) (.univ 0) := by
  have h := ((check (colimits 100) testScope (embed (genericMark 11)) (.univ 0)).get
    (by decide +kernel)).down
  rw [raw_embed] at h
  exact h

theorem propTyped (Γ : Env) : Judges (Input.stage Γ) propProof (mark 2) := by
  have h : Judges (Input.stage Γ) propProof (LocalSelection.onEdge A 2) :=
    (LocalSelection.localEdgeProp (Input.stage Γ)).app (Rows.rowTyped Γ)
  have m : Judges (Input.stage Γ) (mark 2) (.univ 0) :=
    (markChecked scopeRises).replace (inputMap Γ)
  exact h.conv m propBeta

end RSTT.FlatParameters.Derivation.Promotion.Extension
