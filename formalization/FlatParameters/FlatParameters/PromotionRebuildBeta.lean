import FlatParameters.PromotionPremise

/-! Compare the first slice of the interpolation with the earlier normalized extension. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Interpolation
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Square
open Corners.Trace
open Corners.Trace.Rows (D H)
def acceptedAt := accepted (free 0) (free 1) (free 5) (free 8) (free 10) datum
def recoveredAt := rebuild (free 0) (free 1) (free 3) (free 5) (free 11)
  (free 8) datum (free 10)

theorem sideBeta : Conv (acceptedAt 11) (Extension.holds 11) := by
  apply Conv.bind (.refl _)
  apply Conv.two (.refl _)
  refine Conv.trans ?_ (.symm .beta)
  exact ((conversion _ _ 110).get (by decide +kernel)).down

theorem recoveredBeta : Conv (recoveredAt 13) (recAt 13) := by
  apply Conv.bind (.refl _)
  refine Conv.bind ?_ (.two ?_ (.refl _))
  · exact .two (.refl _) (.symm (.trans (.one .beta) .fst))
  · apply Conv.symm
    apply Conv.trans (.two (.refl _) (.one (.one .beta)))
    apply Conv.trans (.two (.refl _) (.one .snd))
    apply Conv.trans (.two (.refl _) .fst)
    apply Conv.trans .beta
    iterate 3 apply Conv.bind (.refl _)
    exact ((conversion _ _ 125).get (by decide +kernel)).down

theorem beta : Conv (raw 2) (goal 2) := by
  have u : Conv (uniqueness I lo meet low same D (Extension.Q D) 2) (injective 2) :=
    .bind (.refl _) (.bind (.refl _) (.bind .beta (.bind .beta (.refl _))))
  have v : Conv (accepted I lo low D (Extension.Q D) N 2) (Extension.admit 2) :=
    sideBeta.subst (Transpose.add Rows.args (Extension.Q D 2))
  have w : Conv (rebuild I lo meet low same D N (Extension.Q D) 2) (Extension.input 2) :=
    recoveredBeta.subst recParams
  exact .bind u (.bind (v.ren Nat.succ)
    (.bind (.refl _) (((w.ren Nat.succ).ren Nat.succ).ren Nat.succ)))

theorem goalProofTyped (Γ : Env) : Judges (Input.stage Γ) rawProof (arr Units.stationary goal 2) :=
  (rawTyped Γ).conv (.pi (Units.stationaryTyped Γ) ((goalTyped Γ).wk (Units.stationary 2)))
    (.bind (.refl _) (beta.ren Nat.succ))

end Square
end RSTT.FlatParameters.Derivation.Promotion.Interpolation
