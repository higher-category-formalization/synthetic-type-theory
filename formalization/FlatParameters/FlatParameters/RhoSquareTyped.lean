import FlatParameters.RhoComparisonSlots

/-! Type the actual comparison square and change the endpoints of the path computed above. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

namespace Seam

open Squares (X A stage)
open Pullback.Standard (frame res)
open Literal (H Δ)

namespace Reinsert
open Pullback.Standard (displayed displayedTotal forget forgetEdge)

namespace Square
open Family (arrows)

namespace Slots
open Transpose (add)
open Pullback.Standard.Use (commute)
open Pullback.Standard.Variables (checkAfter)

def edgeScope (n : Nat) := (context n).bind (l 19)
theorem sourceTyped0 (Γ : Env) :
    Judges ((stage Γ 0).bind (arrows 5)) (onSource M 6) (.univ 0) :=
  checkAfter (u:=first (free 19) 20) (t:=.univ 0) (edgeScope 0)
    (SubOK.under (μ:=.plain) (b:=l 19) (assign0 Γ)) (by decide +kernel)
theorem squareTyped0 (Γ : Env) : Judges (stage Γ 0) (square 0 5) (.univ 0) := by
  have m := checkAfter (u:=diagram 0 19) (t:=.univ 0) (context 0) (assign0 Γ) (by decide +kernel)
  refine At.cast m ?_ ?_ <;> decide +kernel
theorem triangleTyped0 (Γ : Env) : Judges (stage Γ 0) (triangleLaw 0) (square 0 5) := by
  have h : Judges (stage Γ 0) (triangleLaw 0) (rawSquare 0) :=
    .lam (Family.arrowsTyped Γ 0) (.lam (sourceTyped0 Γ) (proofTyped0 Γ))
  exact h.conv (squareTyped0 Γ) compared0
theorem sourceTyped1 (Γ : Env) :
    Judges ((stage Γ 1).bind (arrows 5)) (onSource M 6) (.univ 1) :=
  checkAfter (u:=first (free 19) 20) (t:=.univ 1) (edgeScope 1)
    (SubOK.under (μ:=.plain) (b:=l 19) (assign1 Γ)) (by decide +kernel)
theorem squareTyped1 (Γ : Env) : Judges (stage Γ 1) (square 1 5) (.univ 1) := by
  have m := checkAfter (u:=diagram 1 19) (t:=.univ 1) (context 1) (assign1 Γ) (by decide +kernel)
  refine At.cast m ?_ ?_ <;> decide +kernel
theorem triangleTyped1 (Γ : Env) : Judges (stage Γ 1) (triangleLaw 1) (square 1 5) := by
  have h : Judges (stage Γ 1) (triangleLaw 1) (rawSquare 1) :=
    .lam (Family.arrowsTyped Γ 1) (.lam (sourceTyped1 Γ) (proofTyped1 Γ))
  exact h.conv (squareTyped1 Γ) compared1
end Slots
end Square
end Reinsert
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
