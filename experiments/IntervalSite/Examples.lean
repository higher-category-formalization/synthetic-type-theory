import TriangulatedModel.ThickFailure
import TriangulatedModel.ThickSeparation

/-! Downstream use of the endpoint counterexample and the comparison tests. -/
open CategoryTheory Opposite HomotopicalAlgebra HigherToposTheory
open RSTT.IntervalSite
open scoped Simplicial TinyInterval.Derived SSet.modelCategoryQuillen

universe u
noncomputable section
attribute [local instance] kanQuillenModelCategory

example {d : SimplexCategory} (i j : Value (chain.obj d)) : i ≤ j ∨ j ≤ i :=
  comparable i j

example : original.Normal := original.normal_iff.mpr original_separated

example : ¬full.Endpoints :=
  fun h => full_not_separated (full.endpoints_iff.mp h)

example : ¬full.Normal :=
  fun h => full_not_separated (full.separate_chains (full.normal_iff.mp h))

example (d : SimplexCategory) (j : chain.obj d ⟶ Square) :
    reindex j spike = ⊥ := chain_zero j

example : start spike = ⊥ ∧ finish spike = ⊥ ∧ ¬spike ≤ reindex (drop I) (finish spike) := by
  refine ⟨start_zero,finish_zero,?_⟩
  rw [finish_zero,map_bot]
  exact fun h => visible (le_bot_iff.mp h)

example : ∃ f g : interval.{u} ⟶ shift.obj interval,
    applyAt f ⊥ = applyAt g ⊥ ∧ applyAt f ⊤ = applyAt g ⊤ ∧ f ≠ g :=
  ⟨_,_,RSTT.IntervalSite.failure.2.1,RSTT.IntervalSite.failure.2.2,RSTT.IntervalSite.failure.1⟩

example (X : Spaces.{u}) (i j : X ⟶ interval) (n : ℕ) :
    WeakEquivalence ((incl i j).app (op (chain.obj ⦋n⦌))) :=
  simplex_test _ (generated i j) n

example (X : Spaces.{u}) : WeakEquivalence (counit.app X) ↔ WeakEquivalence (constI X) :=
  discrete_iff X

example {X Y : Spaces.{u}} (f : X ⟶ Y) (h : ∀ n,
    WeakEquivalence (flat.map ((powerN n).map f))) : WeakEquivalence f :=
  (separate f).mpr h
