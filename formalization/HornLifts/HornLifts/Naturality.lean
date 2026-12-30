import HornLifts.Universal

/-! # Recovery of a family of choices commutes with base change -/

open CategoryTheory Limits SSet HigherToposTheory
open LeanFormalizations.CompleteSegalSpaces

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts
set_option backward.isDefEq.respectTransparency false

variable {X Y Z B T U : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ T} {r : Z ⟶ U}
  {a : X ⟶ Y} {b : B ⟶ T} {i : Y ⟶ Z} {j : T ⟶ U}

theorem Choices.pull_comp [InnerFibration p] [InnerFibration q] [InnerFibration r]
    (h : IsPullback a p q b) (k : IsPullback i q r j) (c : Choices r) :
    (c.pull k).pull h = c.pull (h.paste_horiz k) := by
  apply Choices.ext
  intro K z
  apply (h.paste_horiz k).hom_ext
  · have e : along k (along h z) = along (h.paste_horiz k) z := by simp [along]
    rw [Choices.pull_eval (h.paste_horiz k), ← Category.assoc,
      Choices.pull_eval, Choices.pull_eval, e]
  · rw [Section.over, Section.over]


def reindex (h : IsPullback a p q b) (hq : IsCocartesianFibration q)
    (c : Coherent q) : Coherent p := by
  have : InnerFibration (opFunctor.map q) := hq.1
  have : InnerFibration (opFunctor.map p) := (isCocartesianFibration_of_isPullback h hq).1
  exact Choices.pull (p := opFunctor.map p) (q := opFunctor.map q)
    (opEquivalence.functor.map_isPullback h) c

theorem reindex_comp (h : IsPullback a p q b) (k : IsPullback i q r j)
    (hr : IsCocartesianFibration r) (c : Coherent r) :
    reindex h (isCocartesianFibration_of_isPullback k hr) (reindex k hr c) =
      reindex (h.paste_horiz k) hr c := by
  unfold reindex
  have : InnerFibration (opFunctor.map r) := hr.1
  have : InnerFibration (opFunctor.map q) := (isCocartesianFibration_of_isPullback k hr).1
  have : InnerFibration (opFunctor.map p) :=
    (isCocartesianFibration_of_isPullback (h.paste_horiz k) hr).1
  rw [Choices.pull_comp]

theorem recovered_pullback (h : IsPullback a p q b) :
    IsPullback (recovered a) (recovered p) (recovered q) (recovered b) := by
  refine IsPullback.of_right ?_ ?_ (row_pullback q)
  · rw [show recovered a ≫ _ = _ from coherentNerveCompRowZeroIso.hom.naturality a,
      show recovered b ≫ _ = _ from coherentNerveCompRowZeroIso.hom.naturality b]
    exact (row_pullback p).paste_horiz h
  · change (coherentNerve ⋙ rowZero).map a ≫ (coherentNerve ⋙ rowZero).map q =
      (coherentNerve ⋙ rowZero).map p ≫ (coherentNerve ⋙ rowZero).map b
    rw [← Functor.map_comp, h.w, Functor.map_comp]

theorem recover_natural (h : IsPullback a p q b) (hq : IsCocartesianFibration q) (c : Coherent q) :
    recover_choices (isCocartesianFibration_of_isPullback h hq) (reindex h hq c) =
    reindex (recovered_pullback h) (row_cocartesian hq) (recover_choices hq c) := by
  change reindex (row_pullback p) (isCocartesianFibration_of_isPullback h hq) (reindex h hq c) =
    reindex (recovered_pullback h) (row_cocartesian hq) (reindex (row_pullback q) hq c)
  rw [reindex_comp, reindex_comp]

/-- Any one choice on the universal family gives the same coherent
choice after classification and recovery, in either order. -/
theorem universal_recover {S : SSet.{u+1}} (F : S ⟶ catInfinity.{u})
    (c : Coherent universal.{u}.projection) :
    recover_choices (familyOf F).cocartesian (pullChoices F c) =
      reindex (recovered_pullback (universal_square F)) (row_cocartesian universal.{u}.cocartesian)
        (recover_choices universal.{u}.cocartesian c) :=
  recover_natural (universal_square F) universal.{u}.cocartesian c

end RSTT.Grothendieck.HornLifts
