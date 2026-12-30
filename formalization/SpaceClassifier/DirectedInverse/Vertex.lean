import DirectedInverse.Left
import ReedyModel.Equivalence

/-!
# A vertexwise test for maps of left fibrations

The initial restriction of each horizontal simplex is a trivial Kan
fibration over the prescribed data. An isomorphism at degree zero
therefore suffices for a levelwise weak equivalence.
-/
open CategoryTheory Limits Opposite HomotopicalAlgebra HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Inverse
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Families.Covariant Transfer.Geometric
universe u v w r
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000


local instance model : ModelCategory SSet.{u} := kanQuillenModelCategory

section
variable {A B C : BisimplicialSet.{u}} {p : A ⟶ C} {q : B ⟶ C} {f : A ⟶ B}

theorem initial_weak (h : IsReedyLeftFibration p) (n : ℕ) :
    WeakEquivalence (relativeHorizontalRestriction p (horizontalInitialVertex n)) := by
  have s : trivialFibrations _ (relativeHorizontalRestriction p (horizontalInitialVertex n)) := by
    rw [← cofibrations_rlp,SSet.modelCategoryQuillen.cofibrations_eq]
    exact h.2 n
  exact ((mem_trivialFibrations_iff _).mp s).2

theorem stage_weak (hp : IsReedyLeftFibration p) (hq : IsReedyLeftFibration q)
    (e : f ≫ q = p) (h : IsIso (f.app (op ⦋0⦌))) (n : ℕ) :
    WeakEquivalence (f.app (op ⦋n⦌)) := by
  let i := horizontalInitialVertex.{u} n
  let k := horizontalWeightedLimitMap f Δ[0]
  have hk : IsIso k := by
    have u : IsIso (k ≫ (horizontalWeightedLimitStdSimplex B 0).hom) := by
      rw [show k = _ from rfl,horizontalWeightedLimitStdSimplex_natural]
      infer_instance
    exact IsIso.of_isIso_comp_right k (horizontalWeightedLimitStdSimplex B 0).hom
  have w (K : SSet.{u}) : horizontalWeightedLimitMap p K =
      horizontalWeightedLimitMap f K ≫ horizontalWeightedLimitMap q K := by
    rw [← e]
    exact (horizontalWeightedLimitFunctor K).map_comp f q
  let t := pullback.map (horizontalWeightedLimitMap p Δ[0]) (horizontalRestriction C i)
    (horizontalWeightedLimitMap q Δ[0]) (horizontalRestriction C i)
    k (𝟙 _) (𝟙 _) (by rw [Category.comp_id]; exact w _) (by simp)
  have ht : IsIso t := by unfold t; infer_instance
  have hr : horizontalWeightedLimitMap f Δ[n] ≫ relativeHorizontalRestriction q i =
      relativeHorizontalRestriction p i ≫ t := by
    apply pullback.hom_ext
    · simp [t]
      exact (horizontalRestrictionNatTrans i).naturality f
    · simp [t]
      exact (w _).symm
  have hu := initial_weak hp n
  have hv := initial_weak hq n
  have hg : WeakEquivalence (horizontalWeightedLimitMap f Δ[n]) :=
    weakEquivalence_of_postcomp_of_fac hr
  exact weakEquivalence_of_precomp_of_fac (horizontalWeightedLimitStdSimplex_natural f n).symm

end

theorem vertex_weak {A B C : Double.{u}} {p : Hom A C} {q : Hom B C} {f : Hom A B}
    (hp : tests.Pass p) (hq : tests.Pass q) (e : q.comp f = p)
    (h : ∀ n, Function.Bijective (fun z : A.level 0 n => f.app z)) : Levelwise f := by
  have w : IsIso ((map f).app (op ⦋0⦌)) := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro n
    exact (isIso_iff_bijective _).mpr (h n.unop.len)
  intro n
  exact (weakEquivalence_iff _).mp (stage_weak ((test_iff _).mp hp) ((test_iff _).mp hq)
    (f := map f) (congrArg map e) w n.unop.len)

end
end RSTT.Simplicial.DirectedUniverse.Inverse
