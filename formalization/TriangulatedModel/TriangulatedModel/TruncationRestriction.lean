import TriangulatedModel.TruncationMere
import TriangulatedModel.AcyclicRestriction
import TriangulatedModel.IsEquiv
import TriangulatedModel.CylinderChange

/-!
# Restriction of sections into a family of propositions

Surjectivity is required only after substitution at the given
parameter. The restriction is a weak equivalence there. It need
not have the right lifting property against monomorphisms.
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


namespace Truncation
open Universe


open HomotopyPushout HomotopyPushout.Section Universe.Split

variable {B : Cubes.{u}} {A X Y K T : Over B}

theorem compare (f : X ⟶ Y) (T : Over B)
    (h : ∀ (K : Over B) (_ : K ⟶ T) (_ : K ⟶ Y),
      trivialFibrations _ (first K X) ∧ trivialFibrations _ (first K Y)) :
    WeakEquivalence (sub T f) := by
  let p := first T X
  let q := first T Y
  have hw : WeakEquivalence (pullback.fst p q) := by
    have w : WeakEquivalence (first ((product X).obj T) Y) :=
      (mem_trivialFibrations_iff _).mp (h _ (fst X T) (snd X T ≫ f)).2 |>.2
    have a := change_square (fst X T) Y
    change WeakEquivalence (pullback.fst (fst X T).left (first T Y))
    rw [← a.isoPullback_inv_fst]
    infer_instance
  have hw' : WeakEquivalence (pullback.snd p q) := by
    have w : WeakEquivalence (first ((product Y).obj T) X) :=
      (mem_trivialFibrations_iff _).mp (h _ (fst Y T) (snd Y T)).1 |>.2
    have a := (change_square (fst Y T) X).flip
    change WeakEquivalence (pullback.snd (first T X) (fst Y T).left)
    rw [← a.isoPullback_inv_snd]
    infer_instance
  let g := pullback.lift (𝟙 _) (sub T f) (show 𝟙 _ ≫ p = sub T f ≫ q from
    (Category.id_comp _).trans (act_first f T).symm)
  have hp : g ≫ pullback.fst p q = 𝟙 _ := pullback.lift_fst _ _ _
  have hq : g ≫ pullback.snd p q = sub T f := pullback.lift_snd _ _ _
  have : WeakEquivalence g := weakEquivalence_of_postcomp_of_fac hp
  rw [← hq]
  infer_instance

variable (i : A ⟶ X) (M : Over X.left) [Fibration M.hom]
    (m : K ⟶ allSections (X := X) (mere M.hom)) (n : K ⟶ atMap i M)

include m n

theorem contract_motive [Epi (sub K i)] :
    trivialFibrations _ (pullback.fst (second K X) M.hom) := by
  apply Truncation.trivial M.hom (IsPullback.of_hasPullback _ _).flip
    (run _ m) (run_over _ m) (sub K i) (read i M n)
  exact (read_over i M n).trans (act_second i K).symm

theorem contract_sections [Epi (sub K i)] :
    trivialFibrations _ (first K (allSections M)) ∧
    trivialFibrations _ (first K (atMap i M)) := by
  have t := contract_motive i M m n
  refine ⟨Products.pulled_trivial _ _ _ t,Products.pulled_trivial _ _ _ ?_⟩
  let s := (IsPullback.of_hasPullback (second K A) (pullback.fst i.left M.hom)).flip
  have a := s.paste_horiz (IsPullback.of_hasPullback i.left M.hom).flip
  rw [← act_second i K] at a
  exact (trivialFibrations _).of_isPullback
    (IsPullback.of_right' a (IsPullback.of_hasPullback (second K X) M.hom).flip) t

omit m n

theorem weak_at (t : T ⟶ allSections (X := X) (mere M.hom))
    (h : ∀ (K : Over B) (_ : K ⟶ T), Epi (sub K i)) :
    WeakEquivalence (sub T (restrict i M)) := by
  apply compare
  intro K k n
  have := h K k
  exact contract_sections i M (k ≫ t) n

theorem witness [Fibration A.hom] [Fibration X.hom]
    (t : T ⟶ allSections (X := X) (mere M.hom))
    (h : ∀ (K : Over B) (_ : K ⟶ T), Epi (sub K i)) :
    ∃ z : T.left ⟶ Fibers.isEquiv (restrict i M),
      z ≫ Fibers.proof (restrict i M) = T.hom := by
  have : Fibration (allSections M).hom := Products.fibration _ _
  have : Fibration (atMap i M).hom := atMap_fibration i M (HomotopyPushout.sharp A)
  exact (Fibers.detects _ _).mpr (weak_at i M t h)

theorem along_epi [Fibration A.hom] [Fibration X.hom] [Epi i.left]
    (t : T ⟶ allSections (X := X) (mere M.hom)) :
    ∃ z : T.left ⟶ Fibers.isEquiv (restrict i M),
      z ≫ Fibers.proof (restrict i M) = T.hom :=
  witness i M t fun K _ => epi_of_pullback (act_square i K)

end Truncation
end RSTT.Triangulated
