import ReedyModel
import Pilot.NonStrict
import SimplicialModels.Transfer

/-!
# External tests for the typed horn restriction and the lift display

The restriction is evaluated by the syntax-indexed fragment in
SimplicialModels. The second test uses the geometric display of lifts.
The hypotheses say exactly which fibrancy facts are needed.
-/
namespace RSTT.Simplicial.Transfer.Reedy
open CategoryTheory HomotopicalAlgebra LeanFormalizations.CompleteSegalSpaces
open Double Families Families.Covariant
universe u

theorem interpreted_segal (X : Double.{u}) :
    IsSegalSpace (obj X) ↔
      IsReedyFibrant (obj X) ∧ IsReedyTrivialFibration (map (interpreted X)) := by
  rw [interpreted_eq]
  exact shape_a21 X

/-- One model at the chosen universe level works for all carriers
and families. The lift condition quantifies over partial lifts on
every rectangle boundary, with no uniqueness requirement. -/
theorem geometric_tests :
    ∃ M : ModelCategory BisimplicialSet.{u}, letI := M
      (∀ X : Double.{u}, IsReedyFibrant (obj X) →
        (IsSegalSpace (obj X) ↔ trivialFibrations _ (map (interpreted X)))) ∧
      (∀ ⦃E A : Double.{u}⦄ (p : Hom E A),
        Wall p ↔ trivialFibrations _ (map (a29 p))) ∧
      (∀ ⦃E A : Double.{u}⦄ (p : Hom E A), IsReedyFibrant (obj A) → Fibration (map p) →
        (Wall p ↔ HigherToposTheory.IsHomotopyPullback (a28 (map p)))) := by
  obtain ⟨M, _, fib, triv⟩ := model.{u}
  let _ := M
  refine ⟨M, ?_, ?_, ?_⟩
  · intro X h
    exact (interpreted_segal X).trans ((and_iff_right h).trans (triv _).symm)
  · intro E A p
    exact (wall_a29 p).trans ((rectangleTest _).trans (triv _).symm)
  · intro E A p ha h
    have hp := (fib _).mp h
    exact (directed p hp).trans (homotopy_left fib triv _ ha hp).symm

end RSTT.Simplicial.Transfer.Reedy
