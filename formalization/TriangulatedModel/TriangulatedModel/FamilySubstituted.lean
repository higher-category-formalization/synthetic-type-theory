import TriangulatedModel.FamilyTransport

/-!
# Detecting relative simpliciality after every substitution

An inhabitant of the substituted product over the interval square
is equivalent to the locality condition on the substituted display.
Whenever inhabited the space of all such proofs is contractible.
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


namespace Simplicial.Family
open Universe.Split
variable {A D X B : Cubes.{u}} {p : X ⟶ B} {d : D ⟶ A} {k : D ⟶ X} {f : A ⟶ B}
    (s : IsPullback k d p f)


variable {x y : Over (parametersOf A)} (j : x ⟶ y) [Mono j.left]

include s in
theorem pulled_ext (h : trivialFibrations _ (atComparison p f)) :
    Extends (regionOf A) (source d) j := by
  intro a b l r e
  let z := pullback.snd (base A) d
  have zd : z ≫ d = (source d).hom ≫ base A := pullback.condition.symm
  obtain ⟨c,u,v,w⟩ := transport s j h (a ≫ z) (b ≫ z)
    (by rw [Category.assoc,zd,← Category.assoc,l])
    (by rw [Category.assoc,zd,← Category.assoc,r,Category.assoc])
    (by rw [← Category.assoc,e,Category.assoc])
  let g := pullback.lift y.hom c w.symm
  have g₀ : g ≫ (source d).hom = y.hom := pullback.lift_fst _ _ _
  have g₁ : g ≫ z = c := pullback.lift_snd _ _ _
  refine ⟨g,?_,?_,g₀⟩
  · apply pullback.hom_ext
    · change _ ≫ (source d).hom = _
      rw [Category.assoc,g₀,Over.w]
      exact l.symm
    · change _ ≫ z = _
      rw [Category.assoc,g₁,u]
  · apply pullback.hom_ext
    · change _ ≫ (source d).hom = _
      rw [Category.assoc,g₀]
      exact r.symm
    · change _ ≫ z = _
      rw [Category.assoc,g₁,v]

include s in
theorem change_comparison (h : trivialFibrations _ (atComparison p f)) :
    trivialFibrations _ (comparison d).left := by
  rw [← cofibrations_rlp]
  intro M N i hi
  have mi := (cof_iff _).mp ((cofibration_iff _).mpr hi)
  apply to_rlp
  intro x
  exact @pulled_ext _ _ _ _ _ _ _ _ s _ _ _ mi h

variable [Fibration p]

theorem exists_at (f : A ⟶ B) :
    (∃ a : A ⟶ type p, a ≫ proof p = f) ↔ WeakEquivalence (atComparison p f) := by
  have := source_fib p
  have := sections_fib p
  constructor
  · rintro ⟨g,w⟩
    exact (Fibers.detects (comparison p) (argument f)).mp
      ⟨_,Products.evaluate_over (base B) (predicate p) f g w⟩
  · intro h
    obtain ⟨a,w⟩ := (Fibers.detects (comparison p) (argument f)).mpr h
    exact ⟨_,Products.abstraction_over (base B) (predicate p) f a w⟩

include s in
theorem substituted :
    (∃ a : A ⟶ type p, a ≫ proof p = f) ↔ Reflect.Local d := by
  have : Fibration d := (fibration_iff _).mpr ((fibrations _).of_isPullback s (mem_fibrations p))
  rw [exists_at]
  constructor
  · intro h
    have t : Fibration (atComparison p f) :=
      (fibration_iff _).mpr ((fibrations _).of_isPullback
        (act_square (comparison p) (Over.mk (argument f))) ((fibration_iff _).mp (comparison_fib p)))
    exact (criterion d).mp ((mem_trivialFibrations_iff _).mp
      (change_comparison s ((mem_trivialFibrations_iff _).mpr ⟨t,h⟩))).2
  · intro h
    exact ((mem_trivialFibrations_iff _).mp (of_local s h)).2

include s in
theorem proof_contractible (h : Reflect.Local d) :
    trivialFibrations _ (pullback.fst f (proof p)) := by
  have := source_fib p
  have := sections_fib p
  exact Products.pulled_trivial _ _ f (Fibers.unique (comparison p) (argument f)
    ((exists_at f).mp ((substituted s).mpr h)))

end Simplicial.Family
end RSTT.Triangulated
