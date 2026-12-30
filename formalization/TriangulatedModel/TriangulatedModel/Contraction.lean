import TriangulatedModel.Products
import TriangulatedModel.PathInduction
/-!
# Dependent contractibility

A center c and the paths from c to each element are represented by
a dependent sum and a dependent product using the same identity type
as path induction. Over a trivial fibration the display of these
witnesses is itself a trivial fibration, relatively to every base.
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

namespace Contracts
open Identity

variable {A X E B : Cubes.{u}} (p : E ⟶ B)

abbrev object := Products.object (left p) (eval p)
abbrev center : object p ⟶ E := Products.display (left p) (eval p)
abbrev display : object p ⟶ B := center p ≫ p

abbrev src := eval p ≫ left p
abbrev tgt := eval p ≫ Identity.right p

theorem src_base : src p ≫ p = tgt p ≫ p := by
  unfold src tgt left Identity.right
  rw [Category.assoc, Category.assoc, pullback.condition]

theorem witnesses [Fibration p] : Fibration (display p) := by
  have : Fibration (left p) := (fibration_iff _).mpr
    ((fibrations _).of_isPullback (IsPullback.of_hasPullback p p).flip (mem_fibrations _))
  have : Fibration (eval p) := Identity.fibration _ _ _ _
  have : Fibration (center p) := Products.fibration _ _
  unfold display
  infer_instance

theorem src_trivial [Fibration p] : trivialFibrations _ (src p) :=
  (trivialFibrations _).of_isPullback (source_square p) (problem_trivial _)

theorem tgt_trivial [Fibration p] : trivialFibrations _ (tgt p) := by
  have : Fibration (Identity.right p) := (fibration_iff _).mpr
    ((fibrations _).of_isPullback (IsPullback.of_hasPullback p p) (mem_fibrations _))
  have : Fibration (eval p) := Identity.fibration _ _ _ _
  have : WeakEquivalence (refl p) := (weakEquivalence_iff _).mpr (refl_trivial p).2
  have e : refl p ≫ tgt p = 𝟙 E := by
    rw [tgt, ← Category.assoc, refl_over]
    exact pullback.lift_snd _ _ _
  exact (mem_trivialFibrations_iff _).mpr ⟨inferInstanceAs (Fibration (eval p ≫ Identity.right p)),
    weakEquivalence_of_precomp_of_fac e⟩

theorem extend_endpoint [Fibration p] {x : X ⟶ B} (c : X ⟶ E) (e : c ≫ p = x)
    (h : trivialFibrations _ (pullback.fst x p)) :
    trivialFibrations _ (pullback.fst (pullback.snd c (left p)) (eval p)) := by
  have w : trivialFibrations _ (pullback.fst c (left p)) := by
    have t := (IsPullback.of_hasPullback c (left p)).flip.paste_horiz
      (IsPullback.of_hasPullback p p).flip
    rw [e] at t
    have we : WeakEquivalence (pullback.fst x p) := (weakEquivalence_iff _).mpr h.2
    have f : Fibration (left p) := (fibration_iff _).mpr
      ((fibrations _).of_isPullback (IsPullback.of_hasPullback p p).flip (mem_fibrations _))
    have fe := (fibrations _).of_isPullback (IsPullback.of_hasPullback c (left p)).flip
      (mem_fibrations _)
    have w' : WeakEquivalence (pullback.fst c (left p)) := by
      rw [← t.flip.isoPullback_hom_fst]
      infer_instance
    exact ⟨fe, (weakEquivalence_iff _).mp w'⟩
  have y := (IsPullback.of_hasPullback (pullback.snd c (left p)) (eval p)).flip.paste_vert
    (IsPullback.of_hasPullback c (left p)).flip
  have z := (trivialFibrations _).of_isPullback y (src_trivial p)
  have : WeakEquivalence (pullback.fst c (left p)) := (weakEquivalence_iff _).mpr w.2
  have : Fibration (eval p) := Identity.fibration _ _ _ _
  exact ⟨(fibrations _).of_isPullback (IsPullback.of_hasPullback _ _).flip (mem_fibrations _),
    (weakEquivalence_iff _).mp ((weakEquivalence_postcomp_iff _ _).mp
      ((weakEquivalence_iff _).mpr z.2))⟩

theorem extend [Fibration p] {x : X ⟶ B} {a : A ⟶ object p} {i : A ⟶ X} [Mono i]
    (sq : CommSq a i (display p) x)
    (h : trivialFibrations _ (pullback.fst x p)) : sq.HasLift := by
  obtain ⟨_,_⟩ := (mem_trivialFibrations_iff _).mp h
  let t := IsPullback.of_hasPullback x p
  have z : CommSq (t.lift i (a ≫ center p) (by rw [Category.assoc]; exact sq.w.symm))
      i (pullback.fst x p) (𝟙 _) := ⟨(t.lift_fst _ _ _).trans (Category.comp_id _).symm⟩
  have := (cof_iff i).mpr inferInstance
  let c := z.lift ≫ pullback.snd x p
  have w : c ≫ p = x := by
    unfold c
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, z.fac_right, Category.id_comp]
  have q : CommSq a i (center p) c := by
    constructor
    unfold c
    rw [← Category.assoc, z.fac_left, t.lift_snd]
  have := Products.relift _ _ q (extend_endpoint p c w h)
  exact CommSq.HasLift.mk' ⟨q.lift,q.fac_left,(Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ p) q.fac_right).trans w)⟩

theorem trivial [Fibration p] {x : X ⟶ B}
    (h : trivialFibrations _ (pullback.fst x p)) :
    trivialFibrations _ (pullback.fst x (display p)) := by
  rw [← cofibrations_rlp]
  intro K L i hi
  have := (cof_iff i).mp ((cofibration_iff _).mpr hi)
  constructor
  intro a b sq
  let s := IsPullback.of_hasPullback x (display p)
  have t : CommSq (a ≫ pullback.snd x (display p)) i (display p) (b ≫ x) := by
    constructor
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, sq.w, Category.assoc]
  have e : trivialFibrations _ (pullback.fst (b ≫ x) p) :=
    (trivialFibrations _).of_isPullback
      (IsPullback.of_right' (IsPullback.of_hasPullback _ _).flip
        (IsPullback.of_hasPullback x p).flip) h
  have := extend p t e
  refine CommSq.HasLift.mk' ⟨s.lift b t.lift t.fac_right.symm, ?_, s.lift_fst _ _ _⟩
  apply s.hom_ext
  · rw [Category.assoc, s.lift_fst, sq.w]
  · rw [Category.assoc, s.lift_snd, t.fac_left]

end Contracts
end RSTT.Triangulated
