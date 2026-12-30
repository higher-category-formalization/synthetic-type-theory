import ReedyModel.Structure
import HigherToposTheory.Chapter1.ProperDiagramModelCategories
import HigherToposTheory.Chapter1.KanModelStructure

/-! Select all classes and right properness on the same category of diagrams. -/
open CategoryTheory Limits Opposite HomotopicalAlgebra MorphismProperty
open scoped SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces HigherToposTheory HigherToposTheory.BisimplicialReedy

namespace RSTT.Simplicial.Transfer.Reedy
universe u

local instance splitKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

structure Compatible (M : ModelCategory BisimplicialSet.{u}) : Prop where
  cof : letI := M; cofibrations BisimplicialSet.{u} = monomorphisms _
  fib : letI := M; ∀ ⦃X Y : BisimplicialSet.{u}⦄ (p : X ⟶ Y), Fibration p ↔ IsReedyFibration p
  triv : letI := M; ∀ ⦃X Y : BisimplicialSet.{u}⦄ (p : X ⟶ Y),
    trivialFibrations _ p ↔ IsReedyTrivialFibration p
  weak : letI := M; weakEquivalences BisimplicialSet.{u} =
    diagramWeakEquivalences SimplexCategoryᵒᵖ SSet.{u}
  proper : letI := M; IsRightProper BisimplicialSet.{u}

theorem compatible : ∃ M : ModelCategory BisimplicialSet.{u}, Compatible M := by
  obtain ⟨M, c, f, w, _⟩ := exists_bisimplicialReedyInjectiveModel.{u}
  let _ := M
  have cm : cofibrations BisimplicialSet.{u} = monomorphisms _ := by
    rw [c]
    ext X Y i
    exact injectiveCofibrations_iff_mono i
  refine ⟨M, cm, ?_, ?_, w, ?_⟩
  · intro X Y p
    rw [fibration_iff, f, injectiveFibrations_iff_boundaryMatching]
  · intro X Y p
    rw [← cofibrations_rlp, cm, isReedyTrivialFibration_iff_rlp_monomorphisms]
  · exact isRightProper_diagramModel M w
      (f ▸ injectiveFibrations_le_projectiveFibrations SimplexCategoryᵒᵖ SSet.{u})
      KanModelStructure.rightProper

end RSTT.Simplicial.Transfer.Reedy
