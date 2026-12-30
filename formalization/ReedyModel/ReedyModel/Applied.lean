import Reedy.Native
import ReedyModel.Endpoint
import ReedyModel.General
import ReedyModel.Structure

/-! A single ambient model for the comparisons. No instance escapes
the existential quantifier. -/
namespace RSTT.Simplicial.Transfer.Reedy
open CategoryTheory HomotopicalAlgebra LeanFormalizations.CompleteSegalSpaces
universe u

theorem comparisons :
    ∃ M : ModelCategory BisimplicialSet.{u}, letI := M
      (∀ X : BisimplicialSet.{u}, IsSegalSpace X ↔
        IsReedyFibrant X ∧ trivialFibrations _ (a22Map X)) ∧
      (∀ ⦃E A : BisimplicialSet.{u}⦄ (p : E ⟶ A), Fibration p →
        (IsReedyLeftFibration p ↔ trivialFibrations _ (endpointCorner p).π)) ∧
      (∀ ⦃E A : BisimplicialSet.{u}⦄ (p : E ⟶ A), IsReedyFibrant A → Fibration p →
        (HigherToposTheory.IsHomotopyPullback (a28 p) ↔ IsReedyLeftFibration p)) := by
  obtain ⟨M, _, fib, triv⟩ := model.{u}
  let _ := M
  refine ⟨M, ?_, ?_, ?_⟩
  · intro X
    exact (native_a21 X).trans (and_congr_right fun _ => (triv _).symm)
  · intro E A p h
    exact (left_iff ((fib p).mp h) (endpointCorner p)).trans (triv _).symm
  · intro E A p ha h
    exact homotopy_left fib triv p ha ((fib p).mp h)

end RSTT.Simplicial.Transfer.Reedy
