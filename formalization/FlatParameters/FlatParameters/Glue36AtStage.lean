import FlatParameters.Glue36Motion

/-! Substitute the family and its coherent choices into terms
developed in the context of the gluing map. -/

namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap rows arrow slice)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 34000
set_option maxHeartbeats 6500000
set_option pp.maxSteps 650

namespace Motion
open Transport35.Product
open Transpose (add)

def atStage := add (add (add (fun _ => .univ 0) (X 5)) (A 5)) (W 5)

theorem atStageOK (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) :
    SubOK (Open.context .empty n) (stage Γ n) atStage := by
  have q := (variableW Γ n).conv (linesAt Γ n hn) linesBeta
  unfold Open.context Open.second Open.first atStage
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact q)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact variableA Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact variableX Γ n)
  intro k t ρ h
  cases h.1

theorem mapStage (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) {t b : Expr}
    (h : Judges (Open.context .empty n) t b) :
    Judges (stage Γ n) (sub atStage t) (sub atStage b) :=
  h.replace (atStageOK Γ n hn)

end Motion
end RSTT.FlatParameters.Derivation.Glue36
