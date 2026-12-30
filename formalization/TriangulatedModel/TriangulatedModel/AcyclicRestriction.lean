import TriangulatedModel.DependentSections

/-!
# Acyclic restriction for sharp domains

Products along sharp maps preserve injective fibrations. Restricting
dependent sections along a trivial cofibration between sharp domains
is a trivial fibration. This gives an internal equivalence witness.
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


namespace HomotopyPushout
open Universe Universe.Split
variable {B : Cubes.{u}} {A X Y Z : Over B}


namespace Section

variable (i : A ⟶ X) (M : Over X.left) [Fibration M.hom]

theorem sharp_product (hx : Sharp X) :
    Fibration (allSections M).hom := by
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro K L j hj
  constructor
  intro a x sq
  apply Products.extend X.hom M.hom sq
  intro g e
  let k : Over.mk (a ≫ (allSections M).hom) ⟶ Over.mk x := Over.homMk j sq.w.symm
  have h : trivialCofibrations _ (Products.argument X.hom sq.w.symm) := by
    have : Mono k.left := (cof_iff j).mp ((cofibration_iff _).mpr hj.1)
    exact (mem_trivialCofibrations_iff _).mpr
      ⟨(cof_iff _).mpr (change_square k X).mono_snd_of_mono,hx.change k hj⟩
  have := MorphismProperty.hasLiftingProperty_of_wfs _ _ h (mem_fibrations M.hom)
  have t : CommSq g (Products.argument X.hom sq.w.symm) M.hom (pullback.snd x X.hom) :=
    ⟨e.trans (pullback.lift_snd _ _ _).symm⟩
  exact ⟨t.lift,t.fac_left,t.fac_right⟩

theorem atMap_fibration (ha : Sharp A) : Fibration (atMap i M).hom := by
  have : Fibration (along i M).hom := (fibration_iff _).mpr
    ((fibrations _).of_isPullback (IsPullback.of_hasPullback i.left M.hom).flip
      (mem_fibrations M.hom))
  exact sharp_product (along i M) ha

variable [Mono i.left] [WeakEquivalence i.left] (ha : Sharp A) (hx : Sharp X)

include ha hx in
theorem extend {K L : Over B} (j : K ⟶ L) [Mono j.left]
    (m : K ⟶ allSections M) (n : L ⟶ atMap i M)
    (e : m ≫ restrict i M = j ≫ n) :
    ∃ z : L ⟶ allSections M, j ≫ z = m ∧ z ≫ restrict i M = n := by
  have u := congrArg (read i M) e
  rw [read_restrict,read_natural] at u
  have : Mono (changeBase j X) := (change_square j X).mono_snd_of_mono
  have : Mono ((act i).app L).left := (act_square i L).mono_snd_of_mono
  obtain ⟨z,l,r,w⟩ := Universe.Split.glue (intersection i j) (stable i ha hx K)
    (stable i ha hx L) M.hom (run M m) (read i M n) (second L X)
    ((run_over _ _).trans (change_second j X).symm)
    ((read_over _ _ _).trans (act_second i L).symm) u
  refine ⟨lift M z w,run_ext M ?_,read_ext i M ?_⟩
  · rw [run_natural,run_lift,l]
  · rw [read_restrict,run_lift,r]

include ha hx in
theorem restrict_trivial : trivialFibrations _ (restrict i M).left := by
  rw [← cofibrations_rlp]
  intro K L j hj
  constructor
  intro a b sq
  let x := b ≫ (atMap i M).hom
  let k : Over.mk (j ≫ x) ⟶ Over.mk x := Over.homMk j rfl
  have : Mono k.left := (cof_iff j).mp ((cofibration_iff _).mpr hj)
  let m : Over.mk (j ≫ x) ⟶ allSections M := Over.homMk a (by
    rw [← Over.w (restrict i M),← Category.assoc a,sq.w,Category.assoc]
    rfl)
  let n : Over.mk x ⟶ atMap i M := Over.homMk b rfl
  obtain ⟨z,l,r⟩ := extend i M ha hx k m n (Over.OverMorphism.ext sq.w)
  exact CommSq.HasLift.mk' ⟨z.left,congrArg (fun t => Over.Hom.left t) l,
    congrArg (fun t => Over.Hom.left t) r⟩

include ha hx in
theorem is_equiv : ∃ e : B ⟶ Fibers.isEquiv (restrict i M),
    e ≫ Fibers.proof (restrict i M) = 𝟙 _ := by
  have := sharp_product M hx
  have := atMap_fibration i M ha
  have := ((mem_trivialFibrations_iff _).mp (restrict_trivial i M ha hx)).2
  exact (Fibers.detects _ _).mpr (Fibers.total _ _)

end Section
end HomotopyPushout
end RSTT.Triangulated
