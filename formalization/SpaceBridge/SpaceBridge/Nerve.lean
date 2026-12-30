import LeanFormalizations.CompleteSegalSpaces.YonedaEvaluation
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant
import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne
import LeanFormalizations.Quasicategories.LeftAnodyneCartesianProduct

/-! A left fibration of simplicial sets over a quasicategory induces a
Reedy left fibration of coherent nerves. -/

namespace RSTT.Simplicial.SpaceBridge.Nerve
open CategoryTheory Limits MonoidalClosed
open MorphismProperty (monomorphisms)
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open SSet
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {A B K L : SSet.{u}}
abbrev cotensor (p : A ⟶ B) (i : K ⟶ L) :=
  Functor.PullbackObjObj.ofHasPullback internalHom i p

/-- Identify the whole relative restriction target, retaining both projections. -/
theorem square (p : A ⟶ B) (i : K ⟶ L) :
    IsPullback
      (ordinalGroupoidSingular.map (cotensor p i).fst ≫ (coherentNerveWeightedLimitIso K A).inv)
      (ordinalGroupoidSingular.map (cotensor p i).snd ≫ (coherentNerveWeightedLimitIso L B).inv)
      (horizontalWeightedLimitMap (coherentNerve.map p) K)
      (horizontalRestriction (coherentNerve.obj B) i) := by
  let := ordinalGroupoidAdjunction.rightAdjoint_preservesLimits
  have h := (cotensor p i).isPullback.map ordinalGroupoidSingular
  refine h.of_iso' (Iso.refl _) (coherentNerveWeightedLimitIso K A)
    (coherentNerveWeightedLimitIso L B) (coherentNerveWeightedLimitIso K B) ?_ ?_ ?_ ?_
  · simp
  · simp
  · exact (coherentNerveWeightedLimitIso_natural_target K p).symm
  · exact (coherentNerveWeightedLimitIso_natural_weight i B).symm

def relative (p : A ⟶ B) (i : K ⟶ L) :
    Arrow.mk (relativeHorizontalRestriction (coherentNerve.map p) i) ≅
      Arrow.mk (ordinalGroupoidSingular.map (cotensor p i).π) := by
  let h := square p i
  refine Arrow.isoMk (coherentNerveWeightedLimitIso L A) h.isoPullback.symm ?_
  change (coherentNerveWeightedLimitIso L A).hom ≫ ordinalGroupoidSingular.map (cotensor p i).π =
    relativeHorizontalRestriction (coherentNerve.map p) i ≫ h.isoPullback.inv
  apply h.hom_ext
  · have r := congrArg ordinalGroupoidSingular.map (cotensor p i).π_fst
    rw [Functor.map_comp] at r
    simp only [Category.assoc,h.isoPullback_inv_fst,relativeHorizontalRestriction_fst]
    rw [reassoc_of% r,← Category.assoc,Iso.comp_inv_eq]
    exact (coherentNerveWeightedLimitIso_natural_weight i A).symm
  · have r := congrArg ordinalGroupoidSingular.map (cotensor p i).π_snd
    rw [Functor.map_comp] at r
    simp only [Category.assoc,h.isoPullback_inv_snd,relativeHorizontalRestriction_snd]
    rw [reassoc_of% r,← Category.assoc,Iso.comp_inv_eq]
    exact (coherentNerveWeightedLimitIso_natural_target L p).symm

/-- Apply the initial-vertex test after identifying the relative comparison arrow. -/
theorem coherent_left {p : A ⟶ B} [B.Quasicategory] (hp : leftFibrations p) :
    IsReedyLeftFibration (coherentNerve.map p) := by
  have h : quasicategoryIsofibrations p :=
    (quasicategoryIsofibrations_iff _).mpr
      ⟨⟨leftFibrations_le_innerFibrations _ hp⟩,leftAnodyneExtensions_coherentSource p hp⟩
  refine ⟨coherentNerve_isReedyFibration_of_quasicategoryIsofibrations h,fun n => ?_⟩
  apply ((monomorphisms SSet).rlp.arrow_mk_iso_iff (relative p (horizontalInitialVertex n))).mpr
  exact ordinalGroupoidSingular_rlp_monomorphisms
    (rlp_monomorphisms_internalHomComparison_of_leftAnodyne
      (leftAnodyneExtensions_initialVertex n) hp (cotensor p (horizontalInitialVertex n)))

end
end RSTT.Simplicial.SpaceBridge.Nerve
