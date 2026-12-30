import FlatParameters.ComparisonCubes

/-! The only use of A6 in the gluing argument is the comparison
projection. The entire antecedent, in every dimension, follows
from the two unit comparisons on simplices. -/
namespace RSTT.FlatParameters.Probes.Descent
open TT Derivation.GluingHorn
set_option maxRecDepth 26000
set_option maxHeartbeats 3100000
variable {Γ : Env} {p : Expr}

theorem projectionTests (u : Comparison.Units Γ)
    (b : checks u) (n : Nat) :
    ∃ t, Judges Γ t (Detection.projectionTest n Unary.base Unary.law) := by
  obtain ⟨_,h⟩ := Unary.fromCubes (allCubes u b) n
  exact ⟨_,Unary.testTyped n h⟩

theorem reduction {R : Env → Expr → Prop} (sep : Detection.SeparatesAt 1 R)
    (u : Comparison.Units Γ) (b : checks u) :
    R Γ (Detection.complete Unary.base Unary.law) :=
  Unary.reduction sep (Unary.fromCubes (allCubes u b))

theorem locality (sep : Detection.SeparatesAt 1 (fun Δ x => ∃ t, Judges Δ t x))
    (u : Comparison.Units Γ) (b : checks u) :
    ∃ t, Judges Γ t (LocalCut.localUnary 0) := by
  obtain ⟨_,h⟩ := reduction (R:=fun Δ x => ∃ t, Judges Δ t x) sep u b
  exact ⟨_, Unary.useSectionTyped h⟩

theorem gluing (sep : Detection.SeparatesAt 1 (fun Δ x => ∃ t, Judges Δ t x))
    (u : Comparison.Units Γ)
    (b : checks u) (hp : Judges Γ p TT.cat) :
    ∃ t, Judges Γ t
      (Categories.inner (Directed.product (.one .fst p)) (Directed.familyOn (.one .fst p))) := by
  obtain ⟨_,h⟩ := locality sep u b
  exact ⟨_, Directed.localPointInner hp h⟩

end RSTT.FlatParameters.Probes.Descent
