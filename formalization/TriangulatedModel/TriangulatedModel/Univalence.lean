import TriangulatedModel.Equivalences
import TriangulatedModel.MapExtension
import TriangulatedModel.SmallTrivial

/-!
# Univalence of the small injective universe

A classified equivalence extends from a small boundary with the target
fixed. The target projection is consequently a trivial fibration.
Path induction at the identity gives the comparison with paths of
codes. Its witnesses are internal equivalences in all contexts.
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

namespace Universe.Equivalences
set_option maxHeartbeats 700000

theorem target_trivial : trivialFibrations _ target.{u} := by
  apply trivialFibration_of_small_tests.{u+1,u}
  intro A B i hA hB m
  constructor
  intro a b sq
  let x := a ≫ witness
  have e : x ≫ Maps.tgt = i ≫ b := by
    change (a ≫ witness) ≫ Maps.ends ≫ Maps.right = _
    rw [Category.assoc, ← Category.assoc witness Maps.ends]
    exact sq.w
  have w : WeakEquivalence (Maps.atCode x) := (classified x).mp ⟨a,rfl⟩
  obtain ⟨f,fi,ft,wf⟩ := Maps.extend i hA hB x b e w
  obtain ⟨r,h,k⟩ := extend_witness (a := a) fi.symm wf
  refine CommSq.HasLift.mk' ⟨r,h,?_⟩
  rw [target, display, Category.assoc _ Maps.ends, ← Category.assoc, k]
  exact ft

theorem comparison_weak : WeakEquivalence idToEquiv.{u}.left := by
  have hw : WeakEquivalence (display.{u} ≫ prod.snd) :=
    (weakEquivalence_iff _).mpr target_trivial.2
  exact @Diagonal.weak _ _ display identity Universe.fibrant display_fibration identity_over hw

theorem path_fibration : Fibration (Over.mk (Diagonal.endpoints U.{u})).hom :=
  @Diagonal.fibrant _ Universe.fibrant

theorem univalent (X : Cubes.{u+1}) (x : X ⟶ Maps.pair.{u}) :
    ∃ a : X ⟶ Fibers.isEquiv idToEquiv, a ≫ Fibers.proof idToEquiv = x := by
  let h : Fibration (Over.mk display.{u}).hom := display_fibration
  have := path_fibration.{u}
  have := comparison_weak.{u}
  exact (Fibers.detects idToEquiv x).mpr (Fibers.total x idToEquiv)

theorem witnesses (X : Cubes.{u+1}) (x : X ⟶ Maps.pair.{u}) :
    trivialFibrations _ (pullback.fst x (Fibers.proof idToEquiv)) := by
  let h : Fibration (Over.mk display.{u}).hom := display_fibration
  have := path_fibration.{u}
  have := comparison_weak.{u}
  exact Fibers.unique idToEquiv x (Fibers.total x idToEquiv)

end Universe.Equivalences

/-- LICS Axiom 1, internally at the generic pair of codes. -/
theorem Universe.univalence :
    ∃ u : Universe.Maps.pair.{u} ⟶ Fibers.isEquiv Universe.Equivalences.idToEquiv,
      u ≫ Fibers.proof Universe.Equivalences.idToEquiv = 𝟙 _ :=
  Universe.Equivalences.univalent _ _

end RSTT.Triangulated
