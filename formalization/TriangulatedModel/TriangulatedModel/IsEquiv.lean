import TriangulatedModel.Fibers
/-!
# Internal equivalence witnesses

The predicate is the dependent product over targets of the type of
contractions of the homotopy fiber. It detects geometric equivalences
under every base change. The witnesses extend from arbitrary subobjects
whenever the family map is a weak equivalence.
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

namespace Fibers
open Universe.Split

variable {B X A : Cubes.{u}} {p q : Over B} (f : p ⟶ q)

abbrev isEquiv := Products.object q.hom (Contracts.display (project f))
abbrev proof : isEquiv f ⟶ B := Products.display q.hom (Contracts.display (project f))

variable [Fibration p.hom] [Fibration q.hom]

theorem proof_fibration : Fibration (proof f) := by
  have := project_fibration f
  have := Contracts.witnesses (project f)
  exact Products.fibration _ _

theorem detects (x : X ⟶ B) :
    (∃ a : X ⟶ isEquiv f, a ≫ proof f = x) ↔
      WeakEquivalence ((act f).app (Over.mk x)).left := by
  have := project_fibration f
  rw [← comparison, ← Contracts.criterion]
  constructor
  · rintro ⟨a,e⟩
    exact ⟨Products.evaluate _ _ x a e, Products.evaluate_over _ _ x a e⟩
  · rintro ⟨b,e⟩
    exact ⟨Products.abstraction _ _ x b e, Products.abstraction_over _ _ x b e⟩

theorem unique (x : X ⟶ B) (h : WeakEquivalence ((act f).app (Over.mk x)).left) :
    trivialFibrations _ (pullback.fst x (proof f)) := by
  have := project_fibration f
  exact Products.pulled_trivial _ _ x (Contracts.trivial _ ((comparison f x).mpr h))

theorem relative {x : X ⟶ B} {i : A ⟶ X} [Mono i] {a : A ⟶ isEquiv f}
    (sq : CommSq a i (proof f) x)
    (h : WeakEquivalence ((act f).app (Over.mk x)).left) : sq.HasLift := by
  have := project_fibration f
  exact Products.relift _ _ sq (Contracts.trivial _ ((comparison f x).mpr h))

theorem total (x : X ⟶ B) (f : p ⟶ q) [WeakEquivalence f.left] :
    WeakEquivalence ((act f).app (Over.mk x)).left :=
  weak_after_base_change (IsPullback.of_hasPullback x p.hom).flip
    (IsPullback.of_hasPullback x q.hom).flip (Over.w f)
    (act_second f _) (act_first f _)

end Fibers
end RSTT.Triangulated
