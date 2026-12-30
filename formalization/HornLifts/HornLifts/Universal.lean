import HornLifts.Reedy

/-! # Covariant universal family before and after the coherent nerve -/

open CategoryTheory Limits MorphismProperty SSet HigherToposTheory
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts
open Diagram (code)
open RSTT.Grothendieck.Dual
set_option backward.isDefEq.respectTransparency false

abbrev universal : Family catInfinity.{u} := familyOf (𝟙 _)

variable {B : SSet.{u+1}} (F : B ⟶ catInfinity.{u})

private theorem code_identity : opFunctor.map F ≫ code (𝟙 _) = code F := by
  rw [← Diagram.code_natural, Category.comp_id]

def dualTotal : (familyOf F).total.op ⟶ universal.{u}.total.op :=
  (familyOf_universal (𝟙 _)).lift (Construction.comparison (code F))
    (opFunctor.map (familyOf F).projection ≫ opFunctor.map F) (by
      rw [(familyOf_universal F).w, Category.assoc, code_identity])

theorem dual_square :
    IsPullback (dualTotal F) (opFunctor.map (familyOf F).projection)
      (opFunctor.map universal.{u}.projection) (opFunctor.map F) := by
  refine IsPullback.of_right ?_ ((familyOf_universal (𝟙 _)).lift_snd _ _ _)
    (familyOf_universal (𝟙 _))
  rw [dualTotal, (familyOf_universal (𝟙 _)).lift_fst, code_identity]
  exact familyOf_universal F

def toUniversal : (familyOf F).total ⟶ universal.{u}.total :=
  (opEquivalence.functor.map_surjective
    (X := (familyOf F).total) (Y := universal.{u}.total) (dualTotal F)).choose

/-- The Cartesian code square yields a literal pullback of the
covariant universal family along the original F. -/
theorem universal_square :
    IsPullback (toUniversal F) (familyOf F).projection universal.{u}.projection F := by
  apply IsPullback.of_map_of_faithful opEquivalence.functor
  rw [show opEquivalence.functor.map (toUniversal F) = dualTotal F from
    (opEquivalence.functor.map_surjective
      (X := (familyOf F).total) (Y := universal.{u}.total) (dualTotal F)).choose_spec]
  exact dual_square F

theorem nerve_square :
    IsPullback (coherentNerve.map (toUniversal F)) (coherentNerve.map (familyOf F).projection)
      (coherentNerve.map universal.{u}.projection) (coherentNerve.map F) :=
  nerve_pullback (universal_square F)

/-- Relative tests are valid over any simplicial base. Neither
completeness nor the Segal condition on that base is used here. -/
theorem universal_relative : Relative (coherentNerve.map (familyOf F).projection) :=
  nerve_pullback_relative universal.{u}.cocartesian (universal_square F)

theorem universal_local (e : Δ[1] ⟶ (familyOf F).total) :
    LocalEdge (familyOf F).projection e ↔ LocalEdge universal.{u}.projection (e ≫ toUniversal F) :=
  local_pullback universal.{u}.cocartesian (universal_square F) e

theorem universal_row_local (e : Δ[1] ⟶ rowZero.obj (coherentNerve.obj (familyOf F).total)) :
    LocalEdge (recovered (familyOf F).projection) e ↔ LocalEdge (recovered universal.{u}.projection)
      (e ≫ rowZero.map (coherentNerve.map (toUniversal F))) := by
  rw [row_local (familyOf F).cocartesian, row_local universal.{u}.cocartesian,
    universal_local, Category.assoc, Category.assoc]
  exact iff_of_eq (congrArg (LocalEdge universal.{u}.projection)
    (congrArg (e ≫ ·) (coherentNerveCompRowZeroIso.hom.naturality (toUniversal F)).symm))

def pullChoices (c : Coherent universal.{u}.projection) : Coherent (familyOf F).projection := by
  have : InnerFibration (opFunctor.map (familyOf F).projection) := (familyOf F).cocartesian.1
  have : InnerFibration (opFunctor.map universal.{u}.projection) := universal.{u}.cocartesian.1
  exact Choices.pull (p := opFunctor.map (familyOf F).projection)
    (q := opFunctor.map universal.{u}.projection)
    (opEquivalence.functor.map_isPullback (universal_square F)) c

end RSTT.Grothendieck.HornLifts
