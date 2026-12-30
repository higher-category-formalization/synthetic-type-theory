import RezkComparison.Completeness
import LeanFormalizations.CompleteSegalSpaces.ReedyLeibnizCotensor
import LeanFormalizations.CompleteSegalSpaces.ReedyTerminalMaps
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import Reedy.Interchange
import Reedy.Native

/-! The ambient finite bi-inverse test is equivalent to HCFP completeness
on a Segal space. The comparison uses both horizontal and vertical parameters.
In particular the forward implication checks arbitrary relative extensions. -/
open CategoryTheory CategoryTheory.Limits Opposite SSet
open LeanFormalizations.Quasicategories LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RSTT.RezkComparison
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

open MonoidalCategory MonoidalClosed MorphismProperty
open RSTT.Simplicial.Transfer.Reedy

namespace Ambient

abbrev box {K L U V : SSet.{u}} (i : K ⟶ L) (h : U ⟶ V) :=
  Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i h

variable {K L : SSet.{u}} (W : BisimplicialSet.{u}) (i : K ⟶ L)

/-- The actual restriction of bisimplicial exponential objects. -/
abbrev restrict := (pre (verticallyDiscrete.map i)).app W

theorem terminal_good :
    Good (terminal.from W) i ↔ (monomorphisms SSet).rlp (horizontalRestriction W i) := by
  let f := terminal.from W
  let T := ⊤_ BisimplicialSet.{u}
  let : IsIso (horizontalRestriction T i) :=
    isIso_of_isTerminal (terminalIsTerminal.isTerminalObj (horizontalWeightedLimitFunctor L) T)
      (terminalIsTerminal.isTerminalObj (horizontalWeightedLimitFunctor K) T) _
  let a : Arrow.mk (relativeHorizontalRestriction f i) ≅ Arrow.mk (horizontalRestriction W i) :=
    Arrow.isoMk (CategoryTheory.Iso.refl _)
      (asIso (pullback.fst (horizontalWeightedLimitMap f K) (horizontalRestriction T i)))
      (by rw [CategoryTheory.Iso.refl_hom,Category.id_comp]; exact (relativeHorizontalRestriction_fst f i).symm)
  exact MorphismProperty.arrow_mk_iso_iff _ a

theorem criterion :
    IsReedyTrivialFibration (restrict W i) ↔
    ∀ ⦃U V : SSet.{u}⦄ (h : U ⟶ V) [Mono h] ⦃A B : SSet.{u}⦄ (j : A ⟶ B) [Mono j],
      HasLiftingProperty (box i h).ι (horizontalRestriction (transposeSimplicialSpace W) j) := by
  let t := Functor.PullbackObjObj.ofIsTerminal internalHom
    (verticallyDiscrete.map i) (terminal.from W) terminalIsTerminal
  refine (corner_test t).trans ?_
  exact ⟨fun a _ _ h _ _ _ j hj =>
    (horizontalRestriction_hasLiftingProperty_iff_transpose W (box i h).ι j).mp
      ((terminal_good W (box i h).ι).mp (a h) j hj),
    fun a _ _ h _ => (terminal_good W (box i h).ι).mpr fun _ _ j hj =>
      (horizontalRestriction_hasLiftingProperty_iff_transpose W (box i h).ι j).mpr (a h j)⟩

theorem weight (t : IsReedyTrivialFibration (restrict W i)) :
    (monomorphisms SSet).rlp (horizontalRestriction W i) := by
  intro A B j hj
  apply (horizontalRestriction_hasLiftingProperty_iff_transpose W i j).mpr
  exact (HasLiftingProperty.iff_of_arrow_iso_left
    (MonoidalCategory.Arrow.PushoutProduct.rightUnitor (Arrow.mk i))
    (horizontalRestriction (transposeSimplicialSpace W) j)).mp
      ((criterion W i).mp t (initial.to (𝟙_ SSet.{u})) j)

theorem cotensor {X Y U V : SSet.{u}} [Y.Quasicategory] {p : X ⟶ Y}
    (hp : quasicategoryIsofibrations p) (h : U ⟶ V) [Mono h] :
    HasLiftingProperty (box Weight.source h).ι p := by
  let c := Functor.PullbackObjObj.ofHasPullback internalHom h p
  have hc := quasicategoryIsofibrations_leibnizCotensor hp c
  have he : quasicategoryIsofibrations ((ihom U).map p) :=
    quasicategoryIsofibrations_leibnizCotensor hp
      (Functor.PullbackObjObj.ofIsInitial internalHom (initial.to U) p initialIsInitial)
  let : Quasicategory ((internalHom.obj (op V)).obj Y) := inferInstanceAs ((ihom V).obj Y).Quasicategory
  let : Quasicategory c.pt := (quasicategory_and_isofibration_of_isPullback c.isPullback he).1
  obtain ⟨hi, heq⟩ := (quasicategoryIsofibrations_iff _).mp hc
  apply (HasLiftingProperty.iff_of_arrow_iso_left
    (MonoidalCategory.Arrow.PushoutProduct.braiding (Arrow.mk Weight.source) (Arrow.mk h)) p).mpr
  exact (internalHomAdjunction₂.hasLiftingProperty_iff (box h Weight.source) c).mpr
    ((Weight.lift_iff c.π).mpr heq)

end Ambient

open Ambient

theorem finite_source {W : BisimplicialSet.{u}} (hs : IsSegalSpace W) :
    IsRezkComplete W ↔ IsReedyTrivialFibration (restrict W Weight.source) := by
  constructor
  · intro hc
    apply (criterion W Weight.source).mpr
    intro U V h hm A B j hj
    let : Quasicategory (horizontalWeightedLimit (transposeSimplicialSpace W) A) :=
      quasicategory_transposeHorizontalWeightedLimit_of_isSegalSpace hs A
    exact cotensor (((isCompleteSegalSpaceSpec_iff_transpose_isofibrations W).mp ⟨hs,hc⟩).2 j) h
  · intro t
    apply (a24 hs).mp
    unfold FiniteComplete
    rw [← SSet.rlp_monomorphisms]
    exact weight W Weight.source t

/-- Simultaneous ambient horn and finite bi-inverse tests, RS A.21 and A.25. -/
theorem a25 (W : BisimplicialSet.{u}) :
    IsCompleteSegalSpaceSpec W ↔ IsReedyFibrant W ∧ IsReedyTrivialFibration (a22Map W) ∧
      IsReedyTrivialFibration (restrict W Weight.source) := by
  rw [← and_assoc, ← native_a21]
  exact and_congr_right finite_source

end
end RSTT.RezkComparison
