import FlatParameters.Glue36Action
import FlatParameters.Glue36Present

/-! LICS 2026, Lemma 36. The explicit gluing map preserves all local cocartesian edges. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

open Transport35.Product
open GluingHorn.LocalCut (localUnary)
def preserves (n : Nat) := Expr.bind .lam (localUnary 0)
  (.bind .lam Closing.condition (Closing.finalOp n))
def preservation := (localUnary 0).fn ((Categories.pointSimp (B 5) (A 5)).fn
  (GlueLift.Preserves (B 5) (A 5) (bundle X A W 5) (glue X A W 5)))
theorem closes : Expr.bind .pi (localUnary 0) (.bind .pi Closing.condition Closing.full) =
    preservation := by decide +kernel
theorem preservesTyped (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) :
    Judges (stage Γ n) (preserves n) preservation := by
  rw [← closes]
  exact .lam (Family.localitySort _) (.lam (Closing.conditionSort Γ n)
    (Closing.finalTyped Γ n hn))

def entire (n : Nat) := Transport35.assumptions n .lam (preserves n)
def statement (n : Nat) := Transport35.assumptions n .pi preservation
theorem entireTyped0 (Γ : Env) : Judges Γ (entire 0) (statement 0) :=
  Transport35.close (preservesTyped Γ 0 (.inl rfl))
theorem entireTyped1 (Γ : Env) : Judges Γ (entire 1) (statement 1) :=
  Transport35.close (preservesTyped Γ 1 (.inr rfl))

namespace Applied
open RelativeGluing (Product)
open GlueLift (Preserves)
variable {Γ : Env} {x a u w c : Expr}

theorem gluePreserves (hc : Judges Γ c (localUnary 0))
    (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a ((Product x).fn (.univ 0)))
    (hu : Judges Γ u (Categories.four (Product x) a))
    (hw : Judges Γ w (Categories.coherent (Product x) a)) :
    let s := args x a w
    (∃ z, Judges Γ z (Categories.four (Product x) (B s))) ∧
    ∃ k, Judges Γ k (Preserves (Product x) a (B s) (map s)) :=
  presents (preservesTyped .empty 1 (.inr rfl)) hc hx ha hu hw

theorem glueFromFour (hc : Judges Γ c (localUnary 0))
    (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a ((Product x).fn (.univ 0)))
    (hu : Judges Γ u (Categories.four (Product x) a)) :
    let s := args x a (choices u)
    (∃ z, Judges Γ z (Categories.four (Product x) (B s))) ∧
    ∃ k, Judges Γ k (Preserves (Product x) a (B s) (map s)) :=
  gluePreserves hc hx ha hu (choicesTyped hu)

theorem glueByDescent (sep : Detection.SeparatesAt 1 (fun Δ d => ∃ t, Judges Δ t d))
    (tests : Probes.Comparison.Units Γ) (checked : Probes.Descent.checks tests)
    (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a ((Product x).fn (.univ 0)))
    (hu : Judges Γ u (Categories.four (Product x) a)) :
    let s := args x a (choices u)
    (∃ z, Judges Γ z (Categories.four (Product x) (B s))) ∧
    ∃ k, Judges Γ k (Preserves (Product x) a (B s) (map s)) := by
  obtain ⟨_,hc⟩ := Probes.Descent.locality sep tests checked
  exact glueFromFour hc hx ha hu
end Applied

end RSTT.FlatParameters.Derivation.Glue36
