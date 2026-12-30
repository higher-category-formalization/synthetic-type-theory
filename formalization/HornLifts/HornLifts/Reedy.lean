import HornLifts.Change
import HornLifts.Grothendieck
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveAdjunction
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveRowZero
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant
import LeanFormalizations.CompleteSegalSpaces.CompleteSegalPullbacks

/-! # The family in complete Segal spaces

Base change preserves all three relative conditions, even when the
new base has no completeness or Segal hypothesis.
-/

open CategoryTheory Limits MorphismProperty SSet HigherToposTheory
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts

set_option backward.isDefEq.respectTransparency false

structure Relative {E B : BisimplicialSet.{u}} (p : E ⟶ B) : Prop where
  reedy : IsReedyFibration p
  inner : ∀ (n : ℕ) (i : Fin (n + 3)), 0 < i → i < Fin.last (n + 2) →
    (monomorphisms SSet.{u}).rlp (relativeHorizontalRestriction p Λ[n + 2, i].ι)
  rezk : (monomorphisms SSet.{u}).rlp
    (relativeHorizontalRestriction p coherentIso.sourceInclusion)

theorem Relative.pull {E B D T : BisimplicialSet.{u}}
    {p : E ⟶ B} {q : D ⟶ T} {a : D ⟶ E} {g : T ⟶ B}
    (h : Relative p) (s : IsPullback a q p g) : Relative q where
  reedy := isReedyFibration_of_isPullback s h.reedy
  inner n i h₀ h₁ := (monomorphisms SSet.{u}).rlp.of_isPullback
    (isPullback_relativeHorizontalRestriction_of_isPullback s _) (h.inner n i h₀ h₁)
  rezk := (monomorphisms SSet.{u}).rlp.of_isPullback
    (isPullback_relativeHorizontalRestriction_of_isPullback s _) h.rezk

variable {B X T Y : SSet.{u}} {p : X ⟶ B}

theorem category_family [B.Quasicategory] (hp : IsCocartesianFibration p) :
    IsCompleteSegalSpaceSpec (coherentNerve.obj X) ∧
    IsCompleteSegalSpaceSpec (coherentNerve.obj B) ∧ Relative (coherentNerve.map p) := by
  have := (criterion.mp hp).1
  have := quasicategory_of_innerFibration p
  have hX : IsCompleteSegalSpaceSpec (coherentNerve.obj X) :=
    coherentNerve_completeSegal_conditions_of_quasicategory X
  have hB : IsCompleteSegalSpaceSpec (coherentNerve.obj B) :=
    coherentNerve_completeSegal_conditions_of_quasicategory B
  have h := coherentNerve_isReedyFibration_of_quasicategoryIsofibrations
    ((categoricalFibrations_iff_quasicategoryIsofibrations p).mp hp.categoricalFibrations)
  exact ⟨hX, hB, h, relativeHorizontalRestriction_innerHorn_rlp_monomorphisms h hX.1 hB.1,
    relativeHorizontalRestriction_coherentSource_rlp_monomorphisms h hX hB⟩

abbrev recovered (p : X ⟶ B) := rowZero.map (coherentNerve.map p)

theorem row_pullback (p : X ⟶ B) :
    IsPullback (coherentNerveCompRowZeroIso.hom.app X) (recovered p) p
      (coherentNerveCompRowZeroIso.hom.app B) :=
  IsPullback.of_horiz_isIso ⟨(coherentNerveCompRowZeroIso.hom.naturality p).symm⟩

theorem row_cocartesian (hp : IsCocartesianFibration p) :
    IsCocartesianFibration (recovered p) :=
  isCocartesianFibration_of_isPullback (row_pullback p) hp

theorem row_local (hp : IsCocartesianFibration p)
    (e : Δ[1] ⟶ rowZero.obj (coherentNerve.obj X)) :
    LocalEdge (recovered p) e ↔ LocalEdge p (e ≫ coherentNerveCompRowZeroIso.hom.app X) :=
  local_pullback hp (row_pullback p) e

/-- Comparison of actual simultaneous choices, including their naturality.
All isomorphisms and both composites act strictly on sections. -/
def recover_choices (hp : IsCocartesianFibration p) :
    Coherent p ≃ Coherent (recovered p) := by
  have : InnerFibration (opFunctor.map p) := hp.1
  have : InnerFibration (opFunctor.map (recovered p)) := (row_cocartesian hp).1
  exact Choices.change (opFunctor.mapIso (coherentNerveCompRowZeroIso.app X))
    (opFunctor.mapIso (coherentNerveCompRowZeroIso.app B))
    (opEquivalence.functor.map_isPullback (row_pullback p)).w

theorem nerve_pullback {q : Y ⟶ T} {a : Y ⟶ X} {g : T ⟶ B} (s : IsPullback a q p g) :
    IsPullback (coherentNerve.map a) (coherentNerve.map q)
      (coherentNerve.map p) (coherentNerve.map g) := by
  let : PreservesLimits coherentNerve.{u} := coherentNerveAdjunction.rightAdjoint_preservesLimits
  exact coherentNerve.map_isPullback s

theorem nerve_pullback_relative [B.Quasicategory]
    {q : Y ⟶ T} {a : Y ⟶ X} {g : T ⟶ B} (hp : IsCocartesianFibration p)
    (s : IsPullback a q p g) : Relative (coherentNerve.map q) :=
  (category_family hp).2.2.pull (nerve_pullback s)

end RSTT.Grothendieck.HornLifts
