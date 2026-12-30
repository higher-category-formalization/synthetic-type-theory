import SpaceBridge.Row
import LeanFormalizations.CompleteSegalSpaces.CompleteSegalPullbacks
import LeanFormalizations.CompleteSegalSpaces.ReedyLiftIteration
import LeanFormalizations.CompleteSegalSpaces.HorizontalColumnCounit
import LeanFormalizations.CompleteSegalSpaces.RezkRestrictionTranspose
import LeanFormalizations.CompleteSegalSpaces.CompleteSegalCotensor
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne

/-! Relative comparison of maps by transposed Reedy lifting. -/
open CategoryTheory Limits Opposite SSet MorphismProperty
open LeanFormalizations.Quasicategories LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RSTT.Simplicial.SpaceBridge
open Transfer Transfer.Reedy DirectedUniverse
universe u v
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

variable {A E X : BisimplicialSet.{u}} {p : E ⟶ X}

theorem columnsLeft (h : IsReedyLeftFibration p) {U V : SSet.{u}} (j : U ⟶ V) [Mono j] :
    leftFibrations (relativeHorizontalRestriction (horizontalColumnFunctors.flip.map p) j) := by
  have v : ∀ n, Good p (horizontalInitialVertex n) := h.2
  have c : ∀ ⦃X Y Z : SSet.{u}⦄ (i : X ⟶ Y) (k : Y ⟶ Z), [Mono k] →
      Good p i → Good p (i ≫ k) → Good p k :=
    fun _ _ _ i k _ => good_cancel h.1 i k
  obtain ⟨Q,e⟩ := good_llp p
  rw [e] at v c
  rintro _ _ _ ⟨i,hi⟩
  have a := LeftHorns.left Q.llp v c i hi
  rw [← e] at a
  exact (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose p _ j).mp
    (a j inferInstance)

theorem segalTotal (h : IsReedyLeftFibration p) (hx : IsSegalSpace X) : IsSegalSpace E := by
  refine ⟨isReedyFibrant_of_isReedyFibration h.1 hx.1,fun n i h₀ h₁ => ?_⟩
  rw [← SSet.rlp_monomorphisms]
  let k := (SSet.horn (n+2) i).ι
  have hb : (monomorphisms SSet).rlp (horizontalRestriction X k) := by
    rw [SSet.rlp_monomorphisms]
    exact hx.2 n i h₀ h₁
  have ha : Good p k := fun _ _ j hj =>
    (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose p _ j).mpr
      (columnsLeft h j _ ⟨i,h₁⟩)
  rw [← relativeHorizontalRestriction_fst p k]
  exact (monomorphisms SSet).rlp.comp_mem _ _ ha
    ((monomorphisms SSet).rlp.of_isPullback (IsPullback.of_hasPullback _ _).flip hb)

theorem columnFib (h : IsReedyLeftFibration p) (hx : IsSegalSpace X)
    {U V : SSet.{u}} (j : U ⟶ V) [Mono j] :
    SSet.categoricalFibrations (relativeHorizontalRestriction (horizontalColumnFunctors.flip.map p) j) := by
  let q := horizontalColumnFunctors.flip.map p
  let a := horizontalWeightedLimitMap q U
  let b := horizontalRestriction (transposeSimplicialSpace X) j
  have he := quasicategory_transposeHorizontalWeightedLimit_of_isSegalSpace (segalTotal h hx) U
  have hb := innerFibration_transposeHorizontalRestriction_of_isSegalSpace hx j
  have hf := innerFibrations.of_isPullback (IsPullback.of_hasPullback a b).flip
    ((innerFibration_iff _).mp hb)
  let : (relativeHorizontalRestrictionTarget q j).Quasicategory := by
    apply (quasicategory_iff_of_isTerminal (pullback.fst a b ≫ terminal.from _) terminalIsTerminal).mpr
    rw [innerFibration_iff]
    exact innerFibrations.comp_mem _ _ hf ((innerFibration_iff _).mp
      ((quasicategory_iff_of_isTerminal (terminal.from _) terminalIsTerminal).mp he))
  have hl := columnsLeft h j
  exact categoricalFibrations_of_quasicategoryIsofibrations
    ((quasicategoryIsofibrations_iff _).mpr
      ⟨⟨leftFibrations_le_innerFibrations _ hl⟩,leftAnodyneExtensions_coherentSource _ hl⟩)

/-- A zero-row lift extends in every vertical degree. The matching
target is a quasicategory because the base is Segal. -/
theorem counitLift (ha : IsReedyFibrant A) (h : IsReedyLeftFibration p) (hx : IsSegalSpace X) :
    HasLiftingProperty (verticallyDiscreteAdjRowZero.counit.app A) p := by
  let F := (CategoryTheory.Functor.flipping (C := SimplexCategoryᵒᵖ) (D := SimplexCategoryᵒᵖ)
    (E := Type u)).functor
  apply (F.hasLiftingProperty_iff_of_isEquivalence _ _).mp
  apply hasLiftingProperty_of_categoricalAnodyneExtensions_relativeMatching
    (categoricalAnodyneExtensions_horizontalColumn_verticallyDiscreteCounit ha)
  intro n
  exact (categoricalFibrations.arrow_mk_iso_iff
    (relativeHorizontalRestrictionBoundaryArrowIso (F.map p) n)).mp
      (columnFib h hx (SSet.boundary n).ι)

end
end RSTT.Simplicial.SpaceBridge
