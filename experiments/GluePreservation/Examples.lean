import FlatParameters.Glue36Preserves

namespace RSTT.FlatParameters.GluePreservationExamples
open TT Derivation
open Derivation.RelativeGluing (Product)
open Derivation.Glue36
set_option maxHeartbeats 3500000
set_option maxRecDepth 33000
set_option pp.maxSteps 500

example : Judges .empty (entire 0) (statement 0) := entireTyped0 _
example : Judges .empty (entire 1) (statement 1) := entireTyped1 _

-- A genuine family over Cat × I. Keep the resulting map, the four tests on
-- its codomain, and a witness of preservation attached to that same map.
def base := TT.cat
def source := MarkedRows.pulled base TT.objects

example {Γ : Env} {c : Expr} (hc : Judges Γ c (GluingHorn.LocalCut.localUnary 0)) :
    ∃ u, Judges Γ u (Categories.four (Product base) source) ∧
    let s := Applied.args base source (Applied.choices u)
    (∃ z, Judges Γ z (Categories.four (Product base) (Applied.B s))) ∧
    ∃ k, Judges Γ k (GlueLift.Preserves (Product base) source (Applied.B s) (Applied.map s)) := by
  have h := Categories.categoryTyped Γ
  have d := Categories.objectsTyped Γ
  obtain ⟨u,hu⟩ := MarkedRows.pulledFour h d (Categories.decoder Γ)
  exact ⟨u,hu,Applied.glueFromFour hc h (MarkedRows.pulledTyped h d) hu⟩

-- The same conclusion in an open environment from the explicit descent inputs.
example {Γ : Env} {x a u : Expr}
    (sep : Detection.SeparatesAt 1 (fun Δ d => ∃ t, Judges Δ t d))
    (t : Probes.Comparison.Units Γ) (e : Probes.Descent.checks t)
    (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a ((Product x).fn (.univ 0)))
    (hu : Judges Γ u (Categories.four (Product x) a)) :
    let s := Applied.args x a (Applied.choices u)
    ∃ k, Judges Γ k (GlueLift.Preserves (Product x) a (Applied.B s) (Applied.map s)) :=
  (Applied.glueByDescent sep t e hx ha hu).2

end RSTT.FlatParameters.GluePreservationExamples
