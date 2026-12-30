import TriangulatedModel.Cumulative
import TriangulatedModel.MapExtension
import TriangulatedModel.SmallTrivial

/-! Independent checks of size changes, small-pair lifting and relative function codes. -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
attribute [local instance] kanQuillenModelCategory

#print axioms fibration_of_small_tests
#print axioms trivialFibration_of_small_tests
#print axioms fibration_ulift
#print axioms Universe.small_extend
#print axioms Universe.small_equivalence_extension
#print axioms Universe.fibrant
#print axioms Universe.Maps.ends_fibration
#print axioms Universe.Maps.name_weak
#print axioms Universe.Maps.extend
#print axioms Universe.Cumulative.universe_pullback
#print axioms Universe.Cumulative.inclusion_pullback
#print axioms Universe.Cumulative.decodeIso_natural

example {X Y : Cubes.{u}} (p : X ⟶ Y)
    (h : ∀ ⦃A B : Cubes.{u}⦄ (i : A ⟶ B), (∀ j d, Small.{0} ((A.obj j).obj d)) →
      (∀ j d, Small.{0} ((B.obj j).obj d)) →
      trivialCofibrations Cubes i → HasLiftingProperty i p) :
    Fibration (Functor.whiskerRight p SSet.uliftFunctor.{v,u}) := by
  have := fibration_of_small_tests.{u,0} p h
  exact fibration_ulift p

open Universe Universe.Maps

/-- The extension agrees with both given endpoints and the entire given function code. -/
example {A B : Cubes.{u+1}} (i : A ⟶ B) [Mono i] (hA : CellSmall A) (hB : CellSmall B)
    (a : A ⟶ base.{u}) (b : B ⟶ U.{u}) (w : a ≫ tgt = i ≫ b)
    (h : WeakEquivalence (atCode a)) :
    ∃ (x : B ⟶ U.{u}) (f : B ⟶ base.{u}),
      i ≫ x = a ≫ src ∧ i ≫ f = a ∧ f ≫ ends = prod.lift x b ∧
        WeakEquivalence (atCode f) := by
  obtain ⟨f,e,t,u⟩ := Maps.extend i hA hB a b w h
  refine ⟨f ≫ src,f,by rw [← Category.assoc,e],e,?_,u⟩
  apply prod.hom_ext
  · rw [Category.assoc, prod.lift_fst]
  · rw [Category.assoc, prod.lift_snd]; exact t

/-- A small display is classified at the next level by promoting its chosen name. -/
example {X E : Cubes.{u+1}} (p : E ⟶ X) [Fibration p] (h : IsSmall p) :
    ∃ (a : X ⟶ U.{u}) (k : E ⟶ Total.{u}), IsPullback k p generic a ∧
      IsPullback (upFunctor.map k ≫ Cumulative.inclusionTotal)
        (upFunctor.map p) generic (Cumulative.promote a) := by
  obtain ⟨a,k,s⟩ := classify p h
  exact ⟨a,k,s,Cumulative.promote_pullback s⟩

end RSTT.Triangulated
