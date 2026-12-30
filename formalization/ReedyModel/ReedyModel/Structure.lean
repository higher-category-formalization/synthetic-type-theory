import HigherToposTheory.Chapter1.BisimplicialReedyInjective
import LeanFormalizations.CompleteSegalSpaces.BisimplicialReedyTrivialLifting

/-! The HTT model is kept local. In particular this import does not install
a second global model category instance on simplicial spaces. -/
open CategoryTheory Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces

namespace RSTT.Simplicial.Transfer.Reedy
open HomotopicalAlgebra MorphismProperty HigherToposTheory.BisimplicialReedy
universe u


theorem model :
    ∃ M : ModelCategory BisimplicialSet.{u}, letI := M
      (cofibrations BisimplicialSet.{u} = monomorphisms _) ∧
      (∀ ⦃X Y : BisimplicialSet.{u}⦄ (p : X ⟶ Y), Fibration p ↔ IsReedyFibration p) ∧
      (∀ ⦃X Y : BisimplicialSet.{u}⦄ (p : X ⟶ Y),
        trivialFibrations _ p ↔ IsReedyTrivialFibration p) := by
  obtain ⟨M, c, f, _⟩ := exists_bisimplicialReedyInjectiveModel.{u}
  let _ := M
  have cm : cofibrations BisimplicialSet.{u} = monomorphisms _ := by
    rw [c]
    ext X Y i; exact injectiveCofibrations_iff_mono i
  refine ⟨M, cm, ?_, ?_⟩
  · intro X Y p
    rw [fibration_iff, f, injectiveFibrations_iff_boundaryMatching]
  · intro X Y p
    rw [← cofibrations_rlp, cm, isReedyTrivialFibration_iff_rlp_monomorphisms]

end RSTT.Simplicial.Transfer.Reedy
