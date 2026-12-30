import TriangulatedModel.ThickSieve
import TriangulatedModel.Mapping

/-! The same finite comparison argument works for the weak
equivalence test on internal homs, using two-out-of-three. -/

open CategoryTheory Opposite TinyInterval.Derived
open MonoidalCategory MonoidalClosed HomotopicalAlgebra HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen TinyInterval.Derived
namespace RSTT.IntervalSite
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
attribute [local instance] kanQuillenModelCategory

abbrev Raw := (Objectᵒᵖ × SimplexCategoryᵒᵖ) ⥤ Type u
abbrev uncurryEquiv : Spaces.{u} ≌ Raw.{u} := Functor.currying

private def tensorUncurry (X : Spaces.{u}) :
    uncurryEquiv.functor ⋙ tensorLeft (uncurryEquiv.functor.obj X) ≅
    tensorLeft X ⋙ uncurryEquiv.functor := Iso.refl _

@[instance_reducible] def closed (X : Spaces.{u}) : Closed X where
  rightAdj := uncurryEquiv.functor ⋙ ihom (uncurryEquiv.functor.obj X) ⋙ uncurryEquiv.inverse
  adj := (((uncurryEquiv.toAdjunction.comp
    (ihom.adjunction (uncurryEquiv.functor.obj X))).ofNatIsoLeft (tensorUncurry X)).comp
      uncurryEquiv.symm.toAdjunction).ofNatIsoLeft
        (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ uncurryEquiv.unitIso.symm ≪≫
          Functor.rightUnitor _)

scoped instance siteClosed : MonoidalClosed Spaces.{u} := ⟨closed⟩

def ComparisonLocal (Z : Spaces.{u}) :=
  ∀ ⦃X : Spaces.{u}⦄ (i j : X ⟶ interval), WeakEquivalence ((pre (incl i j)).app Z)

namespace Cover
variable {W X Z : Spaces.{u}}

theorem preswap (m : W ⟶ X) (i j : X ⟶ interval) :
    (pre m).app Z ≫ (pre (incl (m ≫ i) (m ≫ j))).app Z =
      (pre (incl i j)).app Z ≫ (pre (submap m i j)).app Z := by
  rw [← NatTrans.comp_app,← NatTrans.comp_app,← pre_map,← pre_map]
  rfl

theorem weak_cancel (hz : ComparisonLocal Z) (m : W ⟶ X) (i j : X ⟶ interval)
    (h : WeakEquivalence ((pre (submap m i j)).app Z)) : WeakEquivalence ((pre m).app Z) := by
  have := hz i j
  have := hz (m ≫ i) (m ≫ j)
  exact weakEquivalence_of_postcomp_of_fac (preswap m i j)

theorem pre_iso (m : W ⟶ X) [IsIso m] : IsIso ((pre m).app Z) := by
  refine ⟨(pre (inv m)).app Z,?_,?_⟩
  · rw [← NatTrans.comp_app,← pre_map, IsIso.inv_hom_id,pre_id,NatTrans.id_app]
  · rw [← NatTrans.comp_app,← pre_map, IsIso.hom_inv_id,pre_id,NatTrans.id_app]

def weak (hz : ComparisonLocal Z) : Rule.{u} where
  holds _ _ g := WeakEquivalence ((pre g).app Z)
  iso _ _ g _ := by
    have := pre_iso (Z := Z) g
    infer_instance
  extend _ _ g i j := weak_cancel hz g i j

theorem chain_cancellative (m : W ⟶ X) [IsIso (onChains.map m)] (D : Simplices.{u}) :
    IsIso ((pre m).app (fromChains.obj D)) := by
  let E := fromChains.obj D
  have bij (T : Spaces.{u}) : Function.Bijective
      (fun f : T ⟶ (ihom X).obj E => f ≫ (pre m).app E) := by
    have : IsIso (onChains.map (m ▷ T)) :=
      show IsIso ((onChains.map m) ▷ onChains.obj T) from inferInstance
    have h := (transfer (m ▷ T) D).mpr (by
      constructor
      · exact fun _ _ k => (cancel_epi _).mp k
      · exact fun g => ⟨inv _ ≫ g,IsIso.hom_inv_id_assoc _ _⟩)
    constructor
    · intro f g e
      apply uncurry_injective
      apply h.injective
      exact (uncurry_pre_app E f m).symm.trans ((congrArg uncurry e).trans (uncurry_pre_app E g m))
    · intro f
      obtain ⟨g,e⟩ := h.surjective (uncurry f)
      refine ⟨curry g,?_⟩
      exact (curry_pre_app m g).trans ((congrArg curry e).trans (curry_uncurry f))
  obtain ⟨g,e⟩ := (bij _).surjective (𝟙 ((ihom W).obj E))
  refine ⟨g,(bij _).injective ?_,e⟩
  change (((pre m).app E ≫ g) ≫ (pre m).app E) = 𝟙 _ ≫ (pre m).app E
  change g ≫ (pre m).app E = _ at e
  rw [Category.assoc,e,Category.comp_id,Category.id_comp]

end Cover

theorem fromChains_local (D : Simplices.{u}) : ComparisonLocal (fromChains.obj D) := by
  intro X i j
  have := comparison_iso i j
  have := Cover.chain_cancellative (incl i j) D
  infer_instance

theorem Test.weak {P : Object} {X Z : Spaces.{u}} (w : Test P) (a : X ⟶ represented P)
    (h : w.Covered) (hz : ComparisonLocal Z) : WeakEquivalence ((pre (w.inclusion a)).app Z) :=
  w.applies a h (Cover.weak hz)

end
end RSTT.IntervalSite
