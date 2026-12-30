import FlatParameters.RhoBottom

/-! Inserting the reflexive path leaves the first edge unchanged. Its displayed section is preserved by projection. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Pullback
namespace Standard
open Squares (A X stage)
open Family (whole arrows boundary)

def value (n : Nat) := app bottom (app (toPullback n) W)
def original := app Family.edge W

theorem first (n : Nat) : Conv (value n 6) (original 6) := by
  apply Conv.trans .beta
  apply Conv.trans (.two (.refl _) (.one (.one .beta)))
  apply Conv.trans (.two (.refl _) (.trans (.one .snd) .fst))
  apply Conv.trans .beta
  apply Conv.trans _ (Conv.symm .beta)
  refine Conv.bind (.refl _) (.pack (.refl _) ?_ ?_)
  · exact .trans (.two (.trans (.one .fst) (.trans (.one .beta) .fst)) (.refl _)) .beta
  · refine .two (.trans (.one .snd) (.trans (.one (.trans (.two .beta (.refl _)) .beta))
      .fst)) (.refl _)

variable (Γ : Env) (n : Nat)
theorem preserveTyped
    (m : Judges (stage Γ n) (toPullback n 5) (arr boundary target 5))
    (l : Judges (stage Γ n) (bottom 5) (arr target arrows 5)) :
    Judges (stage Γ n) (trivial 5) (η n 5) := by
  have z := Family.zTyped Γ n
  have j := (m.wk (boundary 5)).app z
  have q := (l.wk (boundary 5)).app j
  have r := ((Family.edgeTyped Γ n).wk (boundary 5)).app z
  have t := Judges.ident ((Family.arrowsTyped Γ n).wk (boundary 5)) q r
  exact .lam (Family.boundaryTyped Γ n) ((Judges.refl r).conv t (.two (first n).symm (.refl _)))

theorem space0 : Judges (stage Γ 0) (target 5) (.univ 0) :=
  targetTyped Γ 0 (Variables.baseTyped0 Γ) (Variables.displayTyped0 Γ) (Variables.resTyped0 Γ)
theorem arrow0 : Judges (stage Γ 0) (bottom 5) (arr target arrows 5) :=
  bottomTyped Γ 0 (space0 Γ) (forgetEdgeTyped Γ 0 (Variables.baseTyped0 Γ)
    (Variables.displayTyped0 Γ) (Variables.sectionTyped0 Γ))
theorem map0 : Judges (stage Γ 0) (toPullback 0 5) (arr boundary target 5) :=
  toPullbackTyped Γ 0 (Variables.baseTyped0 Γ) (Variables.displayTyped0 Γ) (Variables.resTyped0 Γ)
    (changeTyped0 Γ)
theorem preserves0 : Judges (stage Γ 0) (trivial 5) (η 0 5) :=
  preserveTyped Γ 0 (map0 Γ) (arrow0 Γ)
theorem comparison0 : Judges (stage Γ 0) (proof 0) (equivalence 0 5) :=
  compareTyped Γ 0 (Variables.baseTyped0 Γ) (Variables.displayTyped0 Γ) (Variables.resTyped0 Γ)
    (.inl rfl) (assembledReady0 _) (changeTyped0 Γ) (equivalent0 Γ)

theorem space1 : Judges (stage Γ 1) (target 5) (.univ 1) :=
  targetTyped Γ 1 (Variables.baseTyped1 Γ) (Variables.displayTyped1 Γ) (Variables.resTyped1 Γ)
theorem arrow1 : Judges (stage Γ 1) (bottom 5) (arr target arrows 5) :=
  bottomTyped Γ 1 (space1 Γ) (forgetEdgeTyped Γ 1 (Variables.baseTyped1 Γ)
    (Variables.displayTyped1 Γ) (Variables.sectionTyped1 Γ))
theorem map1 : Judges (stage Γ 1) (toPullback 1 5) (arr boundary target 5) :=
  toPullbackTyped Γ 1 (Variables.baseTyped1 Γ) (Variables.displayTyped1 Γ) (Variables.resTyped1 Γ)
    (changeTyped1 Γ)
theorem preserves1 : Judges (stage Γ 1) (trivial 5) (η 1 5) :=
  preserveTyped Γ 1 (map1 Γ) (arrow1 Γ)
theorem comparison1 : Judges (stage Γ 1) (proof 1) (equivalence 1 5) :=
  compareTyped Γ 1 (Variables.baseTyped1 Γ) (Variables.displayTyped1 Γ) (Variables.resTyped1 Γ)
    (.inr rfl) (assembledReady1 _) (changeTyped1 Γ) (equivalent1 Γ)
end Standard

end Pullback
end RSTT.FlatParameters.Derivation.Promotion.Rho
