import TriangulatedModel.SimplicialModel

/-!
# Comparison with the Reedy model

Restriction and right Kan extension form a Quillen equivalence
from the localized cubical model to Reedy simplicial spaces.
We choose the localized model explicitly in this namespace only.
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
namespace Reflect
variable {X Y E B : Cubes.{u}} (k : X ⟶ Y) (p : E ⟶ B)

namespace Model

theorem internal_fib : fib p ↔ Fibration p ∧
    ∃ a : B ⟶ Simplicial.Family.type p, a ≫ Simplicial.Family.proof p = 𝟙 B :=
  (fib_iff p).trans (internal_localization p)

theorem detect {p : E ⟶ B} {q : Y ⟶ B} {f : E ⟶ Y} (w : f ≫ q = p)
    (hp : fib p) (hq : fib q) : weak f ↔ WeakEquivalence f := by
  obtain ⟨_,hx⟩ := (localized p).mp ((fib_iff p).mp hp)
  obtain ⟨_,hy⟩ := (localized q).mp ((fib_iff q).mp hq)
  rw [weak_iff]
  exact ⟨fun h => Simplicial.Relative.detect w ((Simplicial.Relative.criterion p).mpr hx)
    ((Simplicial.Relative.criterion q).mpr hy) (fun n =>
      (TinyInterval.Derived.weak_iff _).mp h (op ⦋n⦌)),
    fun _ => restriction_weak _⟩

theorem restriction_cof (h : cofs k) : cofibrations _ (restrict.map k) :=
  inclusion_quillen.map_cofibration k h

theorem simplices_proper : IsRightProper Simplices.{u} :=
  isRightProper_diagramModel model (classes SimplexCategoryᵒᵖ).weak
    ((classes SimplexCategoryᵒᵖ).fib ▸
      injectiveFibrations_le_projectiveFibrations SimplexCategoryᵒᵖ SSet.{u})
    KanModelStructure.rightProper

theorem stable {s : X ⟶ Y} {t : X ⟶ E} {q : Y ⟶ B}
    (sq : IsPullback s t q p) [Fibration p] (h : weak q) : weak t :=
  (weak_iff t).mpr ((isRightProper_iff _).mp simplices_proper (sq.map restrict)
    (Chain.restrict_fib p) ((weak_iff q).mp h))

theorem stable_local {s : X ⟶ Y} {t : X ⟶ E} {q : Y ⟶ B}
    (sq : IsPullback s t q p) (l : LocalFibration p) (h : weak q) : weak t := by
  have := local_fibration p l
  exact stable p sq h

local instance : ModelCategory Cubes.{u} := structureOn

theorem equivalences : WeakEquivalence k ↔ WeakEquivalence (restrict.map k) :=
  (weakEquivalence_iff k).trans (weak_iff k)

theorem fibrations_iff : Fibration p ↔ LocalFibration p :=
  (fibration_iff p).trans (fib_iff p)

theorem right_proper : IsRightProper Cubes.{u} := by
  rw [isRightProper_iff]
  intro A C D M s t q p sq hp hq
  exact (weakEquivalence_iff t).mpr (stable_local p sq ((fibrations_iff _).mp hp)
    ((weakEquivalence_iff q).mp hq))

theorem adjunction : IsQuillenAdjunction inclusion.{u} := by
  constructor
  · exact fun _ _ i h => restriction_cof i h
  · exact fun _ _ i h => ⟨restriction_cof i h.1,h.2⟩

theorem criterion : adjunction.{u}.WeakEquivalenceCriterion := by
  intro M N _ _ f
  rw [equivalences,Adjunction.homEquiv_counit,weakEquivalence_postcomp_iff]

theorem left : adjunction.{u}.leftDerived.IsEquivalence :=
  adjunction.left_isEquivalence_iff_criterion.mpr criterion

theorem right : adjunction.{u}.rightDerived.IsEquivalence :=
  adjunction.right_isEquivalence_iff_criterion.mpr criterion

end Model
end Reflect
end RSTT.Triangulated
