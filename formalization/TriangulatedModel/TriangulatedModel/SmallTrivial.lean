import TriangulatedModel.SmallTest

/-!
# Small tests for trivial fibrations

A representable times a vertical boundary inclusion is a small mono.
The resulting pointwise trivial fibration is a weak equivalence. The
independent relative test supplies the injective fibration.
-/
open CategoryTheory Opposite SSet
open TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
attribute [local instance] kanQuillenModelCategory

theorem trivialFibration_of_small_tests {X Y : Cubes.{u}} (p : X ⟶ Y)
    (h : ∀ ⦃A B : Cubes.{u}⦄ (i : A ⟶ B), (∀ j d, Small.{v} ((A.obj j).obj d)) →
      (∀ j d, Small.{v} ((B.obj j).obj d)) → Mono i → HasLiftingProperty i p) :
    trivialFibrations Cubes p := by
  refine ⟨(fibration_iff _).mp (fibration_of_small_tests.{u,v} p ?_),?_⟩
  · intro A B i a b t
    exact h i a b ((cof_iff _).mp ((cofibration_iff _).mpr t.1))
  apply (weakEquivalence_iff _).mp
  rw [TinyInterval.Derived.weak_iff]
  intro j
  suffices s : trivialFibrations SSet.{u} (p.app j) from (mem_trivialFibrations_iff _).mp s |>.2
  rw [← cofibrations_rlp,modelCategoryQuillen.cofibrations_eq,rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  have e : ∀ d, Small.{v} ((Δ[n] : SSet.{u}).obj d) :=
    fun d => small_of_injective (f := stdSimplex.objEquiv) stdSimplex.objEquiv.injective
  have k : ∀ d, Small.{v} ((∂Δ[n] : SSet.{u}).obj d) := by
    intro d
    have := e d
    exact small_of_injective (β := (Δ[n] : SSet.{u}).obj d) Subtype.val_injective
  let P := j.unop
  have c := (parameters_quillen (represent P)).map_cofibration (boundary.{u} n).ι
    ((cofibration_iff _).mp ((SSet.modelCategoryQuillen.cofibration_iff _).mpr inferInstance))
  exact ((Represent.adjunction P).hasLiftingProperty_iff _ p).mp
    (h _ (SmallTest.smallRepresent P _ k) (SmallTest.smallRepresent P _ e)
      ((cof_iff _).mp ((cofibration_iff _).mpr c)))

end RSTT.Triangulated
