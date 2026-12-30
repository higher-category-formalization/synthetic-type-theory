import FlatParameters.RhoDisplayedApply

/-! Restriction from a total triangle to its ordinary horn over a local cocartesian first edge. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

open Squares (X A stage)
open Pullback.Standard (displayedTotal forget res forgetEdge target)
open Pullback.Standard.Variables (checkAfter)

open Family (arrows)
def statement (n : Nat) := all arrows fun m =>
  arr (app Family.isLocal m) (isEquiv (Seam.onSource m) (Seam.byEdge m) (Seam.restriction n m))
def theoremType (n : Nat) := hypotheses n (statement n 5)
def solution (n : Nat) :=
  sub (Seam.Reinsert.Square.Slots.enlarged n) (Seam.Reinsert.Square.Slots.cancelAt n 22)
def derivation (n : Nat) := abstractOver n (solution n)
theorem solve0 (Γ : Env) : Judges (stage Γ 0) (solution 0) (statement 0 5) := by
  have z := checkAfter (u:=Seam.Reinsert.Square.Slots.cancelAt 0 22)
    (t:=Seam.Reinsert.Square.Slots.concludes 0 22)
    (Seam.Reinsert.Square.Slots.extendContext 0) (Seam.Reinsert.Square.Slots.final0 Γ)
    (by decide +kernel)
  refine Literal.castType z ?_
  decide +kernel
theorem promote0 (Γ : Env) : Judges Γ (derivation 0) (theoremType 0) :=
  @conclude Γ 0 (solution 0) (statement 0 5) (solve0 Γ)
theorem solve1 (Γ : Env) : Judges (stage Γ 1) (solution 1) (statement 1 5) := by
  have z := checkAfter (u:=Seam.Reinsert.Square.Slots.cancelAt 1 22)
    (t:=Seam.Reinsert.Square.Slots.concludes 1 22)
    (Seam.Reinsert.Square.Slots.extendContext 1) (Seam.Reinsert.Square.Slots.final1 Γ)
    (by decide +kernel)
  refine Literal.castType z ?_
  decide +kernel
theorem promote1 (Γ : Env) : Judges Γ (derivation 1) (theoremType 1) :=
  @conclude Γ 1 (solution 1) (statement 1 5) (solve1 Γ)
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
