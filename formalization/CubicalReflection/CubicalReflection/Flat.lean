import CubicalReflection.Resolution
import LeanFormalizations.CompleteSegalSpaces.ReedySliceRestriction
import HigherToposTheory.Chapter1.CartesianKanMonoidalModel

/-! The vertical mapping spaces for reflected targets. Parameters are
arbitrary simplicial sets held constant in the horizontal variable. -/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces ReedySliceRestriction
namespace TinyInterval.Derived
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
local instance flatKan : ModelCategory SSet.{u} := kanQuillenModelCategory

/-- The vertical simplicial parameter is unchanged by restriction. -/
abbrev flat (K : SSet.{u}) : Cubes.{u} := (Functor.const _).obj K

abbrev maps (X : Cubes.{u}) (Y : Simplices.{u}) := verticalMappingObject (restrict.obj X) Y

def parameters (X : Cubes.{u}) (Y : Simplices.{u}) (K : SSet.{u}) :
    (K ⟶ maps X Y) ≃ (X ⊗ flat K ⟶ embed.obj Y) :=
  (verticalMappingFamilyEquiv _ _ K).trans (inclusion.homEquiv (X ⊗ flat K) Y)

/-- The untruncated section space over a fixed parameter. -/
abbrev sections {E B : Simplices.{u}} (p : E ⟶ B) {X : Cubes.{u}}
    (f : X ⟶ embed.obj B) :=
  verticalSliceMappingSpace p ((inclusion.homEquiv _ _).symm f)

def sectionParameters {E B : Simplices.{u}} (p : E ⟶ B) {X : Cubes.{u}}
    (f : X ⟶ embed.obj B) (K : SSet.{u}) :
    (K ⟶ sections p f) ≃
      {a : X ⊗ flat K ⟶ embed.obj E // a ≫ embed.map p = CartesianMonoidalCategory.fst _ _ ≫ f} :=
  (verticalSliceMappingSpaceHomEquiv _ _ _).trans
    (Equiv.subtypeEquiv (inclusion.homEquiv (X ⊗ flat K) E) (by
      intro a
      change restrict.obj (X ⊗ flat K) ⟶ E at a
      change a ≫ p = restrict.map (CartesianMonoidalCategory.fst X (flat K)) ≫
        (inclusion.homEquiv X B).symm f ↔ (inclusion.homEquiv (X ⊗ flat K) E) a ≫ embed.map p = _
      rw [← inclusion.homEquiv_naturality_right]
      have h := inclusion.homEquiv_naturality_left
        (CartesianMonoidalCategory.fst X (flat K)) ((inclusion.homEquiv _ _).symm f)
      rw [Equiv.apply_symm_apply] at h
      rw [← h, Equiv.apply_eq_iff_eq]))

/-- The mixed Leibniz map is a Reedy trivial cofibration. The first map
is geometrically acyclic in each column, with no categorical hypothesis. -/
theorem mixed {A B K L : Simplices.{u}} {i : A ⟶ B} {j : K ⟶ L}
    [Mono i] [WeakEquivalence i] [Mono j]
    (s : (curriedTensor BisimplicialSet).PushoutObjObj i j) :
    trivialCofibrations _ s.ι := by
  have rows (d : SimplexCategoryᵒᵖ) : trivialCofibrations _ (s.ι.app d) :=
    (kanQuillen_cartesian_pushoutProduct (rowPushoutProduct s d)
      ((SSet.modelCategoryQuillen.cofibration_iff _).mpr ((NatTrans.mono_iff_mono_app _).mp ‹Mono i› d))
      ((SSet.modelCategoryQuillen.cofibration_iff _).mpr ((NatTrans.mono_iff_mono_app _).mp ‹Mono j› d))).2
        (.inl ((weak_iff _).mp ‹WeakEquivalence i› d))
  change cofibrations _ _ ∧ weakEquivalences _ _
  rw [(classes _).cof, (classes _).weak]
  exact ⟨fun d => (rows d).1, fun d => (rows d).2⟩

/-- Every compatible boundary of maps over a prescribed map of bases extends. -/
theorem slice_trivial {A B : Simplices.{u}} (i : A ⟶ B) [Mono i] [WeakEquivalence i]
    {E D : Simplices.{u}} {p : E ⟶ D} (h : IsReedyFibration p) (f : B ⟶ D) :
    (MorphismProperty.monomorphisms SSet).rlp (restriction i p f) := by
  intro K L j hj
  have : Mono j := hj
  have := mono_parameterMap j
  let s := Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet) i (parameterMap j)
  exact hasLiftingProperty_restriction i p f j s
    (MorphismProperty.hasLiftingProperty_of_wfs _ _ (mixed s)
      ((fibration_iff _).mp ((fib_iff _).mpr h)))

theorem Resolution.relative {X : Cubes.{u}} (R : Resolution X)
    {E D : Simplices.{u}} {p : E ⟶ D} (h : IsReedyFibration p)
    (f : R.target ⟶ embed.obj D) :
    (MorphismProperty.monomorphisms SSet).rlp
      (restriction (restrict.map R.unit) p ((inclusion.homEquiv _ _).symm f)) := by
  have := R.unit_mono
  have := R.unit_weak
  exact slice_trivial _ h _

end
end TinyInterval.Derived
