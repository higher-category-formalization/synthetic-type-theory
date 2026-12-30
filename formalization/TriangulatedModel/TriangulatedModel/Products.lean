import TriangulatedModel.Realignment
import CubicalReflection.Fibrancy

/-!
# Dependent products in the injective model

The adjunction of the actual pullback functor is used. Its relative
lifting property is stronger than preservation of fibrations. One can
also use a trivial fibration after base change to the particular family
of arguments under consideration.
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

namespace Products
open scoped Universe

variable {A X B E D : Cubes.{u}} (p : E ⟶ B) (q : D ⟶ E)

abbrev adj := Adjunction.ofIsLeftAdjoint (Over.pullback p)
abbrev result := (Over.pullback p).rightAdjoint.obj (Over.mk q)
abbrev display := (result p q).hom
abbrev object := (result p q).left

def evaluate (x : X ⟶ B) (a : X ⟶ object p q) (h : a ≫ display p q = x) :
    pullback x p ⟶ D :=
  (((adj p).homEquiv (Over.mk x) (Over.mk q)).symm (Over.homMk a h)).left

theorem evaluate_over (x : X ⟶ B) (a : X ⟶ object p q) (h : a ≫ display p q = x) :
    evaluate p q x a h ≫ q = pullback.snd x p :=
  Over.w (((adj p).homEquiv (Over.mk x) (Over.mk q)).symm (Over.homMk a h))

def abstraction (x : X ⟶ B) (f : pullback x p ⟶ D) (h : f ≫ q = pullback.snd x p) :
    X ⟶ object p q :=
  ((adj p).homEquiv (Over.mk x) (Over.mk q) (Over.homMk f h)).left

theorem abstraction_over (x : X ⟶ B) (f : pullback x p ⟶ D) (h : f ≫ q = pullback.snd x p) :
    abstraction p q x f h ≫ display p q = x :=
  Over.w ((adj p).homEquiv (Over.mk x) (Over.mk q) (Over.homMk f h))

theorem beta (x : X ⟶ B) (f : pullback x p ⟶ D) (h : f ≫ q = pullback.snd x p) :
    evaluate p q x (abstraction p q x f h) (abstraction_over p q x f h) = f := by
  exact congrArg (fun m => Over.Hom.left m)
    (((adj p).homEquiv (Over.mk x) (Over.mk q)).symm_apply_apply (Over.homMk f h))

abbrev argument {x : X ⟶ B} {a : A ⟶ B} {i : A ⟶ X} (w : i ≫ x = a) :=
  Universe.Split.changeBase (show Over.mk a ⟶ Over.mk x from Over.homMk i w) (Over.mk p)

theorem arg_mono {x : X ⟶ B} {a : A ⟶ B} {i : A ⟶ X} [Mono i] (w : i ≫ x = a) :
    Mono (argument p w) := by
  let j : Over.mk a ⟶ Over.mk x := Over.homMk i w
  have : Mono j.left := inferInstanceAs (Mono i)
  exact (Universe.Split.change_square j (Over.mk p)).mono_snd_of_mono

theorem arg_weak [Fibration p] {x : X ⟶ B} {a : A ⟶ B} {i : A ⟶ X}
    [WeakEquivalence i] (w : i ≫ x = a) : WeakEquivalence (argument p w) := by
  let j : Over.mk a ⟶ Over.mk x := Over.homMk i w
  have : WeakEquivalence j.left := inferInstanceAs (WeakEquivalence i)
  have h : Fibration (pullback.fst x p) :=
    (fibration_iff _).mpr ((fibrations _).of_isPullback
      (IsPullback.of_hasPullback _ _).flip (mem_fibrations p))
  exact (isRightProper_iff _).mp proper (Universe.Split.change_square j (Over.mk p)) h
    inferInstance

theorem extend {x : X ⟶ B} {i : A ⟶ X} {a : A ⟶ object p q}
    (sq : CommSq a i (display p q) x)
    (lift : ∀ (g : pullback (a ≫ display p q) p ⟶ D),
      g ≫ q = pullback.snd _ _ →
      ∃ f : pullback x p ⟶ D, argument p sq.w.symm ≫ f = g ∧ f ≫ q = pullback.snd x p) :
    sq.HasLift := by
  let t : Over.mk (a ≫ display p q) ⟶ result p q := Over.homMk a rfl
  let j : Over.mk (a ≫ display p q) ⟶ Over.mk x := Over.homMk i sq.w.symm
  let m := ((adj p).homEquiv _ (Over.mk q)).symm t
  obtain ⟨f,l,h⟩ := lift m.left (Over.w m)
  let n : (Over.pullback p).obj (Over.mk x) ⟶ Over.mk q := Over.homMk f h
  let u := (adj p).homEquiv _ (Over.mk q) n
  have e : j ≫ u = t := by
    apply ((adj p).homEquiv _ (Over.mk q)).symm.injective
    rw [Adjunction.homEquiv_naturality_left_symm]
    unfold u
    rw [Equiv.symm_apply_apply]
    exact Over.OverMorphism.ext l
  exact CommSq.HasLift.mk' ⟨u.left, congrArg (fun m => Over.Hom.left m) e, Over.w u⟩

theorem fibration [Fibration p] [Fibration q] : Fibration (display p q) := by
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro A X i hi
  obtain ⟨hc, hw⟩ := (mem_trivialCofibrations_iff _).mp hi
  have := (cof_iff _).mp hc
  constructor
  intro a x sq
  apply extend p q sq
  intro g e
  have := (cof_iff _).mpr (arg_mono p sq.w.symm)
  have := arg_weak p sq.w.symm
  have t : CommSq g (argument p sq.w.symm) q (pullback.snd x p) :=
    ⟨e.trans (pullback.lift_snd _ _ _).symm⟩
  exact ⟨t.lift,t.fac_left,t.fac_right⟩

theorem relift {x : X ⟶ B} {i : A ⟶ X} [Mono i] {a : A ⟶ object p q}
    (sq : CommSq a i (display p q) x)
    (h : trivialFibrations _ (pullback.fst (pullback.snd x p) q)) : sq.HasLift := by
  apply extend p q sq
  intro g e
  let j := argument p sq.w.symm
  let z := pullback.lift j g (e.trans (pullback.lift_snd _ _ _).symm).symm
  let t : CommSq z j (pullback.fst (pullback.snd x p) q) (𝟙 _) :=
    ⟨(pullback.lift_fst _ _ _).trans (Category.comp_id _).symm⟩
  obtain ⟨_,_⟩ := (mem_trivialFibrations_iff _).mp h
  have : Cofibration j := (cof_iff _).mpr (arg_mono p sq.w.symm)
  refine ⟨t.lift ≫ pullback.snd (pullback.snd x p) q, ?_, ?_⟩
  · change j ≫ _ = _
    rw [← Category.assoc, t.fac_left]
    exact pullback.lift_snd _ _ _
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc, t.fac_right]
    exact Category.id_comp _

theorem pulled_trivial (x : X ⟶ B)
    (h : trivialFibrations _ (pullback.fst (pullback.snd x p) q)) :
    trivialFibrations _ (pullback.fst x (display p q)) := by
  rw [← cofibrations_rlp]
  intro K L i hi
  have := (cof_iff i).mp ((cofibration_iff _).mpr hi)
  constructor
  intro a b sq
  let s := IsPullback.of_hasPullback x (display p q)
  have t : CommSq (a ≫ pullback.snd x (display p q)) i (display p q) (b ≫ x) := by
    constructor
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, sq.w, Category.assoc]
  let j : Over.mk (b ≫ x) ⟶ Over.mk x := Over.homMk b rfl
  let k := Universe.Split.changeBase j (Over.mk p)
  have w : k ≫ pullback.snd x p = pullback.snd (b ≫ x) p :=
    Universe.Split.change_second j _
  have e : trivialFibrations _ (pullback.fst (pullback.snd (b ≫ x) p) q) := by
    rw [← w]
    exact (trivialFibrations _).of_isPullback
      (IsPullback.of_right' (IsPullback.of_hasPullback _ _).flip
        (IsPullback.of_hasPullback (pullback.snd x p) q).flip) h
  have := relift p q t e
  refine CommSq.HasLift.mk' ⟨s.lift b t.lift t.fac_right.symm, ?_, s.lift_fst _ _ _⟩
  apply s.hom_ext
  · rw [Category.assoc, s.lift_fst, sq.w]
  · rw [Category.assoc, s.lift_snd, t.fac_left]

end Products
end RSTT.Triangulated
