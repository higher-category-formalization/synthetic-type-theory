module

public import HigherToposTheory.Chapter1.BisimplicialReedyInjective
public import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
public import LeanFormalizations.CompleteSegalSpaces.BisimplicialReedyTrivialLifting
public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveMappingSpaces
public import LeanFormalizations.CompleteSegalSpaces.ReedyTerminalMaps
import LeanFormalizations.InfinityCosmos.LeibnizCotensor
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
public import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

@[expose] public section

/-!
# RS v5, Lemma A.4 for arbitrary bisimplicial weights

Evaluate the Cartesian pushout product at each outer degree. The
Kan–Quillen pushout-product theorem there gives the injective tests
for the original product. The two-variable lifting adjunction then
applies to any chosen pullback defining the Leibniz cotensor.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra
open HigherToposTheory HigherToposTheory.BisimplicialReedy
open LeanFormalizations.CompleteSegalSpaces
open scoped SSet.modelCategoryQuillen

namespace RSTT.Simplicial.Transfer.Reedy

universe u
variable {K L X Y E A : BisimplicialSet.{u}} {p : E ⟶ A}

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

/-- Evaluation sends the actual square to the pushout product of the two
component maps. No discreteness assumption enters here. -/
noncomputable def evaluateProduct {i : K ⟶ L} {j : X ⟶ Y}
    (s : (curriedTensor BisimplicialSet.{u}).PushoutObjObj i j)
    (d : SimplexCategoryᵒᵖ) :
    (curriedTensor SSet.{u}).PushoutObjObj (i.app d) (j.app d) where
  pt := s.pt.obj d
  inl := s.inl.app d
  inr := s.inr.app d
  isPushout := ((evaluation _ SSet.{u}).obj d).map_isPushout s.isPushout
  ι := s.ι.app d
  inl_ι := NatTrans.congr_app s.inl_ι d
  inr_ι := NatTrans.congr_app s.inr_ι d

theorem mono_product {i : K ⟶ L} {j : X ⟶ Y} [Mono i] [Mono j]
    (s : (curriedTensor BisimplicialSet.{u}).PushoutObjObj i j) : Mono s.ι := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro d
  have : Mono (i.app d) := (NatTrans.mono_iff_mono_app i).mp inferInstance d
  have : Mono (j.app d) := (NatTrans.mono_iff_mono_app j).mp inferInstance d
  exact SSet.mono_pushoutProduct (evaluateProduct s d)

/-- A weak equivalence in either variable gives a trivial cofibration
in each degree. -/
theorem trivial_product {i : K ⟶ L} {j : X ⟶ Y} [Mono i] [Mono j]
    (s : (curriedTensor BisimplicialSet.{u}).PushoutObjObj i j)
    (e : diagramWeakEquivalences SimplexCategoryᵒᵖ SSet.{u} i ∨
      diagramWeakEquivalences SimplexCategoryᵒᵖ SSet.{u} j)
    (d : SimplexCategoryᵒᵖ) : trivialCofibrations SSet.{u} (s.ι.app d) := by
  have hi := (SSet.modelCategoryQuillen.cofibration_iff _).mpr
    ((NatTrans.mono_iff_mono_app i).mp inferInstance d)
  have hj := (SSet.modelCategoryQuillen.cofibration_iff _).mpr
    ((NatTrans.mono_iff_mono_app j).mp inferInstance d)
  apply (kanQuillen_cartesian_pushoutProduct (evaluateProduct s d) hi hj).2
  exact e.imp (fun u => (weakEquivalence_iff _).mpr (u d))
    (fun v => (weakEquivalence_iff _).mpr (v d))

/-- RS A.4, fibration clause. -/
theorem leibniz_fibration (i : K ⟶ L) [Mono i] (hp : IsReedyFibration p)
    (sq : MonoidalClosed.internalHom.PullbackObjObj i p) :
    IsReedyFibration sq.π := by
  apply (injectiveFibrations_iff_boundaryMatching _).mp
  intro X Y j hj
  have : Mono j := (injectiveCofibrations_iff_mono j).mp hj.1
  let s := Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u}) i j
  apply (internalHomAdjunction₂.hasLiftingProperty_iff s sq).mp
  have h := trivial_product s (.inr hj.2)
  exact (injectiveFibrations_iff_boundaryMatching _).mpr hp _ ⟨fun d => (h d).1, fun d => (h d).2⟩

/-- RS A.4, triviality when the displayed map is a trivial fibration. -/
theorem leibniz_trivial (i : K ⟶ L) [Mono i] (hp : IsReedyTrivialFibration p)
    (sq : MonoidalClosed.internalHom.PullbackObjObj i p) :
    IsReedyTrivialFibration sq.π := by
  apply (isReedyTrivialFibration_iff_rlp_monomorphisms _).mpr
  intro X Y j hj
  have : Mono j := hj
  let s := Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u}) i j
  apply (internalHomAdjunction₂.hasLiftingProperty_iff s sq).mp
  exact (isReedyTrivialFibration_iff_rlp_monomorphisms _).mp hp s.ι (mono_product s)

/-- RS A.4, triviality when the weight inclusion is a levelwise weak equivalence. -/
theorem leibniz_trivial_weight (i : K ⟶ L) [Mono i]
    (hi : ∀ d : SimplexCategoryᵒᵖ, simplicialGeometricWeakEquivalences (i.app d))
    (hp : IsReedyFibration p) (sq : MonoidalClosed.internalHom.PullbackObjObj i p) :
    IsReedyTrivialFibration sq.π := by
  apply (isReedyTrivialFibration_iff_rlp_monomorphisms _).mpr
  intro X Y j hj
  have : Mono j := hj
  let s := Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u}) i j
  apply (internalHomAdjunction₂.hasLiftingProperty_iff s sq).mp
  have h := trivial_product s (.inl ((diagramWeakEquivalences_iff_geometric i).mpr hi))
  exact (injectiveFibrations_iff_boundaryMatching _).mpr hp _ ⟨fun d => (h d).1, fun d => (h d).2⟩

/-- Exponentiation by an arbitrary simplicial space preserves Reedy fibrations. -/
theorem ihom_fibration (K : BisimplicialSet.{u}) (hp : IsReedyFibration p) :
    IsReedyFibration ((ihom K).map p) :=
  leibniz_fibration (initial.to K) hp
    (Functor.PullbackObjObj.ofIsInitial MonoidalClosed.internalHom (initial.to K) p initialIsInitial)

/-- Exponentiation also preserves Reedy-fibrant objects. -/
theorem ihom_fibrant (K : BisimplicialSet.{u}) (hA : IsReedyFibrant A) :
    IsReedyFibrant ((ihom K).obj A) :=
  (isReedyFibration_iff_isReedyFibrant_of_isTerminal
    (terminalIsTerminal.isTerminalObj (ihom K) _) ((ihom K).map (terminal.from A))).mp
      (ihom_fibration K ((isReedyFibration_iff_isReedyFibrant_of_isTerminal
        terminalIsTerminal (terminal.from A)).mpr hA))

/-- Restriction of maps into a Reedy-fibrant object along an inclusion. -/
theorem pre_fibration (i : K ⟶ L) [Mono i] (hA : IsReedyFibrant A) :
    IsReedyFibration ((pre i).app A) :=
  leibniz_fibration i
    ((isReedyFibration_iff_isReedyFibrant_of_isTerminal terminalIsTerminal
      (terminal.from A)).mpr hA)
    (Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom i
      (terminal.from A) terminalIsTerminal)

private theorem source_fibrant (hp : IsReedyFibration p) (hA : IsReedyFibrant A) :
    IsReedyFibrant E :=
  (isReedyFibration_iff_isReedyFibrant_of_isTerminal terminalIsTerminal
    (p ≫ terminal.from A)).mp
    (isReedyFibration_comp hp ((isReedyFibration_iff_isReedyFibrant_of_isTerminal
      terminalIsTerminal (terminal.from A)).mpr hA))

/-- RS A.4, fibrancy of the source and target. The source of p is
automatically fibrant. This part even works for nonmonic weights. -/
theorem leibniz_fibrant (i : K ⟶ L) (hp : IsReedyFibration p) (hA : IsReedyFibrant A)
    (sq : MonoidalClosed.internalHom.PullbackObjObj i p) :
    IsReedyFibrant ((ihom L).obj E) ∧ IsReedyFibrant sq.pt := by
  have hs : IsReedyFibration sq.snd := by
    apply (isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp _).mpr
    exact reedyGeneratingTrivialCofibrations.rlp.of_isPullback sq.isPullback
      ((isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp _).mp (ihom_fibration K hp))
  exact ⟨ihom_fibrant L (source_fibrant hp hA), source_fibrant hs (ihom_fibrant L hA)⟩

end RSTT.Simplicial.Transfer.Reedy
