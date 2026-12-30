import TriangulatedModel.Simpliciality

/-!
# Mapping out of the simplicial reflection

Precomposition with the unit is an equivalence of internal function
types for every fibrant simplicial target. The strict lifting result
for the right Kan extensions passes to these targets by the criterion.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


open MonoidalCategory MonoidalClosed

namespace Simplicial

private theorem whisker (A : SSet.{u}) {X Y : SSet.{u}} (i : X ⟶ Y) (h : Mono i) :
    Mono (A ◁ i) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro x y e
  change (x.1,i.app d x.2) = (y.1,i.app d y.2) at e
  obtain ⟨s,t⟩ := Prod.mk.inj e
  exact Prod.ext s ((mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp h d) t)

theorem hom_quillen (A : Cubes.{u}) : IsQuillenAdjunction (ihom.adjunction A) := by
  constructor
  · intro X Y i h
    rw [(classes _).cof] at h ⊢
    exact fun j => whisker (A.obj j) _ (h j)
  · intro X Y i h
    change cofibrations _ _ ∧ weakEquivalences _ _ at h ⊢
    rw [(classes _).cof, (classes _).weak] at h ⊢
    have w (j : Shapeᵒᵖ) := (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).mp
      (((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).mpr
        (show Mono (i.app j) ∧ _ from ⟨h.1 j,h.2 j⟩)).whiskerLeft (A.obj j))
    exact ⟨fun j => (w j).1,fun j => (w j).2⟩

variable {X Y : Cubes.{u}} (R : Resolution X) [IsFibrant Y]

theorem mapping_out (h : IsSimp Y) : WeakEquivalence ((pre R.unit).app Y) := by
  let S := Resolution.choose Y
  have := S.fibrant
  have := (criterion S).mp h
  have := (hom_quillen X).map_fibrant_weakEquivalence S.unit
  have := (hom_quillen R.target).map_fibrant_weakEquivalence S.unit
  have : WeakEquivalence ((pre R.unit).app S.target) :=
    (mem_trivialFibrations_iff _).mp (reflection R S.base) |>.2
  exact weakEquivalence_of_postcomp_of_fac (pre_comm_ihom_map R.unit S.unit)

theorem universal (h : IsSimp Y) : WeakEquivalence (along R.unit Y) :=
  (weak_iff _).mp (mapping_out R h) (op star)

end Simplicial
end RSTT.Triangulated
