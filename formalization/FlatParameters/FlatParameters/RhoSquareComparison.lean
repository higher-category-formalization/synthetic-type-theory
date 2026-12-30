import FlatParameters.RhoSquareCases

/-! Restore the eta path after computing the two ends of the comparison. -/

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

theorem compared0 : Conv (rawSquare 0) (square 0 5) := by
  have e : Conv (before 0 K M Z 8) (after 0 K M Z 8) :=
    .two compareLeft0 compareRight0
  have a : substitute 0 (before 0 K M Z 8) = relation 0 := by decide +kernel
  have b : substitute 0 (after 0 K M Z 8) = commuting 0 M Z 7 := by decide +kernel
  have z : Conv (substitute 0 (before 0 K M Z 8)) (substitute 0 (after 0 K M Z 8)) :=
    e.subst (replaceAt 0 (twice (Literal.etaAt 0)))
  rw [a,b] at z
  exact .bind (.refl _) (.bind (.refl _) z)
theorem compared1 : Conv (rawSquare 1) (square 1 5) := by
  have e : Conv (before 1 K M Z 8) (after 1 K M Z 8) :=
    .two compareLeft1 compareRight1
  have a : substitute 1 (before 1 K M Z 8) = relation 1 := by decide +kernel
  have b : substitute 1 (after 1 K M Z 8) = commuting 1 M Z 7 := by decide +kernel
  have z : Conv (substitute 1 (before 1 K M Z 8)) (substitute 1 (after 1 K M Z 8)) :=
    e.subst (replaceAt 0 (twice (Literal.etaAt 1)))
  rw [a,b] at z
  exact .bind (.refl _) (.bind (.refl _) z)
end Square
end Reinsert
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
