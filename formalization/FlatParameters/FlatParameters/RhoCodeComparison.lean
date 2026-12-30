import FlatParameters.RhoCodeOrigin

/-! Instantiate the seam comparison at the actual path operations. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

namespace Seam

namespace Joint

open Transpose (add)
open Pullback.Standard.Variables (checkAfter)
def context (n : Nat) :=
  (Scope.empty.bind (family n 0)).bind (family n 1)
def args (n : Nat) := add (add (fun _ => .univ 0) (fromTotal n 0)) (fromSections n 0)
def openBase (n : Nat) := base n (free 0) (free 1)
def fullLaw (n : Nat) := inputs n all (statement n (fromTotal n) (fromSections n))
def assembled (n : Nat) := three (derive n) (fromTotal n) (fromSections n) (atStart n)
theorem assignment0 (Γ : Env) : SubOK (context 0).env Γ (args 0) := by
  unfold context args
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact fromSectionsTyped0.closed 0 _)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact fromTotalTyped0.closed 0 _)
  intro j t μ h
  cases h.1
theorem startTyped0 (Γ : Env) : Judges Γ (atStart 0 0) (goal 0 0) := by
  have t : Judges Γ (goal 0 0) (.univ 1) :=
    checkAfter (u:=openBase 0 2) (t:=.univ 1) (context 0) (assignment0 Γ) (by decide +kernel)
  exact (startChecked0.closed 0 _).conv t startBeta0
theorem fullTyped0 (Γ : Env) : Judges Γ (assembled 0 0) (fullLaw 0 0) := by
  have h := (deriveChecked0.app fromTotalTyped0).app fromSectionsTyped0
  exact (h.closed 0 Γ).app (startTyped0 Γ)
theorem assignment1 (Γ : Env) : SubOK (context 1).env Γ (args 1) := by
  unfold context args
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact fromSectionsTyped1.closed 0 _)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact fromTotalTyped1.closed 0 _)
  intro j t μ h
  cases h.1
theorem startTyped1 (Γ : Env) : Judges Γ (atStart 1 0) (goal 1 0) := by
  have t : Judges Γ (goal 1 0) (.univ 2) :=
    checkAfter (u:=openBase 1 2) (t:=.univ 2) (context 1) (assignment1 Γ) (by decide +kernel)
  exact (startChecked1.closed 0 _).conv t startBeta1
theorem fullTyped1 (Γ : Env) : Judges Γ (assembled 1 0) (fullLaw 1 0) := by
  have h := (deriveChecked1.app fromTotalTyped1).app fromSectionsTyped1
  exact (h.closed 0 Γ).app (startTyped1 Γ)
end Joint
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
