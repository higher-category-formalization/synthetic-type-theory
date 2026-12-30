module

public import UniverseExtension.Extend
public import Mathlib.CategoryTheory.Comma.Over.Pullback

/-! Extension along acyclic monomorphisms using a dependent product of monos. -/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty HigherToposTheory

namespace RSTT.Simplicial.UniverseExtension
universe u v

variable {C : Type u} [Category.{v} C] {P E R A B : C}

section Cut
variable [HasPullbacks C]

/-- The dependent product of P ↪ E along E ↪ R is the largest subobject
of R intersecting E in P. Its universal property tests all generalized
elements, including endomorphisms of R. -/
theorem largest (j : P ⟶ E) (m : E ⟶ R) [Mono j] [Mono m]
    [(Over.pullback m).IsLeftAdjoint] :
    ∃ (Q : C) (k : P ⟶ Q) (n : Q ⟶ R), Mono n ∧ IsPullback j k m n ∧
      ∀ ⦃X : C⦄ (x : X ⟶ R), (∃ b : pullback x m ⟶ P, b ≫ j = pullback.snd x m) →
        ∃ y : X ⟶ Q, y ≫ n = x := by
  let F := Over.pullback m
  let adj := Adjunction.ofIsLeftAdjoint F
  let U := F.rightAdjoint.obj (Over.mk j)
  have mn : Mono U.hom := by
    constructor
    intro X x y w
    let a : Over.mk (y ≫ U.hom) ⟶ U := Over.homMk x w
    let b : Over.mk (y ≫ U.hom) ⟶ U := Over.homMk y rfl
    have eq : a = b := by
      apply (adj.homEquiv _ (Over.mk j)).symm.injective
      apply Over.OverMorphism.ext
      apply (cancel_mono j).mp
      exact (Over.w _).trans (Over.w _).symm
    exact congrArg (fun t => t.left) eq
  have fac {X : C} (x : X ⟶ R) (h : ∃ b : pullback x m ⟶ P, b ≫ j = pullback.snd x m) :
      ∃ y : X ⟶ U.left, y ≫ U.hom = x := by
    obtain ⟨b, hb⟩ := h
    let z : F.obj (Over.mk x) ⟶ Over.mk j := Over.homMk b hb
    let w := adj.homEquiv _ _ z
    exact ⟨w.left, Over.w w⟩
  obtain ⟨k,hk⟩ := fac (j ≫ m)
    ⟨pullback.fst _ _, (cancel_mono m).mp (by rw [Category.assoc,pullback.condition])⟩
  refine ⟨_, k, U.hom, mn, ?_, fun _ => fac⟩
  apply IsPullback.mk' hk.symm (fun _ _ _ e _ => (cancel_mono j).mp e)
  intro X a b w
  let g : Over.mk (a ≫ m) ⟶ U := Over.homMk b w.symm
  let h := (adj.homEquiv (Over.mk (a ≫ m)) (Over.mk j)).symm g
  let z := pullback.lift (𝟙 X) a (show 𝟙 X ≫ a ≫ m = a ≫ m by simp)
  have e : h.left ≫ j = pullback.snd (a ≫ m) m := Over.w h
  have f : (z ≫ h.left) ≫ j = a := by rw [Category.assoc,e]; exact pullback.lift_snd ..
  refine ⟨z ≫ h.left,f,(cancel_mono U.hom).mp ?_⟩
  rw [Category.assoc _ k,hk,← Category.assoc _ j,f,w]

end Cut

end RSTT.Simplicial.UniverseExtension
