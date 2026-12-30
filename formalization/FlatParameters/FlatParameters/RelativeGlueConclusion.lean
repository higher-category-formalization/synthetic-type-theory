import FlatParameters.RelativeGlueReady
import FlatParameters.RelativeGlueFields
import FlatParameters.ComparisonConclusion

/-! The relative gluing rule for any map of small families over
a base in U₀ or U₁. Its inputs are the two pointwise conditions
and the relative inner condition on the two families. -/
namespace RSTT.FlatParameters.Derivation.RelativeGluing
open TT TT.Form TT.Induction Disjunction
open GluingHorn (simpleCode hornCode)
set_option maxRecDepth 29000
set_option maxHeartbeats 6600000

def lemma27 (n : Nat) := statement n I TT.simplex lo simpleCode rezkCode hornCode
def account (n : Nat) :=
  evaluate (evaluate (evaluate (combine n 0) (I 0) (TT.simplex 0)) (lo 0)
    Categories.simplicial) Categories.rezk Triangle.hornTest
def proof (n : Nat) (v : Expr) :=
  Expr.two .app (evaluate (account n) simpOver rezkOver) (instantiate n v)

variable {Γ : Env} {v : Expr}

theorem proved {n : Nat}
    (h : Every .empty (innerBody n 0) (innerArgs n 0))
    (k : Every .empty (combine n 0) (finalArgs n 0))
    (hv : Judges Γ v (GluingHorn.LocalCut.localUnary 0)) :
    Judges Γ (proof n v) (lemma27 n 0) := by
  have t := ((specialize k Γ).app (.basic .interval)).app (Triangle.shapeTyped Γ)
  have a := ((t.app (.basic .lo)).app (Categories.simplicialTyped Γ)).app (Categories.rezkTyped Γ)
  have b := (a.app (Triangle.hornTestTyped Γ)).app (simpOverTyped Γ)
  exact (b.app (rezkOverTyped Γ)).app (innerTyped n h hv)

theorem small (hv : Judges Γ v (GluingHorn.LocalCut.localUnary 0)) :
    Judges Γ (proof 0 v) (lemma27 0 0) := proved innerSmall combineSmall hv

theorem large (hv : Judges Γ v (GluingHorn.LocalCut.localUnary 0)) :
    Judges Γ (proof 1 v) (lemma27 1 0) := proved innerLarge combineLarge hv

theorem fromTests (sep : Detection.SeparatesAt 1 (fun Δ x => ∃ t, Judges Δ t x))
    (u : Probes.Comparison.Units Γ) (b : Probes.Descent.checks u) :
    (∃ t, Judges Γ t (lemma27 0 0)) ∧ (∃ t, Judges Γ t (lemma27 1 0)) := by
  obtain ⟨v,hv⟩ := Probes.Descent.locality sep u b
  exact ⟨⟨_,small hv⟩,⟨_,large hv⟩⟩

end RSTT.FlatParameters.Derivation.RelativeGluing
