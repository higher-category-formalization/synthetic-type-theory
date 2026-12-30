import FinYoneda
import RelativeYoneda
import RezkComparison.Discrete
import LeanFormalizations.CompleteSegalSpaces.CompleteSegalPullbacks
import LeanFormalizations.CompleteSegalSpaces.ModelComparison

/-! Higher coefficients on the classifying diagram of finite pointed sets. -/
open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.CompleteSegalSpaces
open RSTT.Simplicial.Transfer.Reedy RSTT.RezkComparison RSTT.Simplicial.Split
open scoped Simplicial SSet.modelCategoryQuillen
namespace RSTT.ClassifyingDiagram.Higher
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000
set_option maxRecDepth 4096
variable {X E W : BisimplicialSet.{u}}

theorem comp {Y : BisimplicialSet.{u}} {p : E ⟶ X} {q : X ⟶ Y}
    (hp : IsReedyLeftFibration p) (hq : IsReedyLeftFibration q) :
    IsReedyLeftFibration (p ≫ q) := by
  refine ⟨isReedyFibration_comp hp.1 hq.1,?_⟩
  intro n A B i hi
  have u {P Q : BisimplicialSet.{u}} (r : P ⟶ Q) := relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct
    (horizontalInitialVertex n) i r
  have := (u p).mp (hp.2 n i hi)
  have := (u q).mp (hq.2 n i hi)
  exact (u _).mpr (by infer_instance)

theorem constant (hc : IsCompleteSegalSpaceSpec W) (hz : (rowZero.obj W).KanComplex) :
    IsReedyLeftFibration (terminal.from W) := by
  let s := CategoryTheory.Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom
    (verticallyDiscrete.map endpoint) (terminal.from W) terminalIsTerminal
  have hp := (isReedyFibration_iff_isReedyFibrant_of_isTerminal terminalIsTerminal
    (terminal.from W)).mpr hc.1.1
  exact ⟨hp,initial_tests s (Groupoidal.discrete hc hz)⟩

theorem baseChange (A : BisimplicialSet.{u}) (h : IsReedyLeftFibration (terminal.from W)) :
    IsReedyLeftFibration (fst A W) := by
  have e : IsPullback (snd A W) (fst A W) (terminal.from W) (terminal.from A) := by
    apply IsPullback.mk' (terminalIsTerminal.hom_ext _ _)
    · intro T a b h k
      exact CartesianMonoidalCategory.hom_ext _ _ k h
    · intro T a b _
      exact ⟨CartesianMonoidalCategory.lift b a, lift_snd _ _,lift_fst _ _⟩
  exact ⟨isReedyFibration_of_isPullback e h.1,fun n =>
    (MorphismProperty.monomorphisms SSet).rlp.of_isPullback
      (isPullback_relativeHorizontalRestriction_of_isPullback e _) (h.2 n)⟩

variable (p : E ⟶ X) (Z : BisimplicialSet.{u}) (a : Vertex X)
abbrev times := fst E Z ≫ p
abbrev fiber (f : E ⟶ X) (b : Vertex X) :=
  pullback (f.app (op ⦋0⦌)) (SSet.const b : Δ[0] ⟶ _)
abbrev coord (f : E ⟶ X) (b : Vertex X) :=
  pullback.fst (f.app (op ⦋0⦌)) (SSet.const b : Δ[0] ⟶ _)
abbrev aux (f : E ⟶ X) (b : Vertex X) :=
  pullback.snd (f.app (op ⦋0⦌)) (SSet.const b : Δ[0] ⟶ _)

abbrev r := op ⦋0⦌
abbrev T := fiber p a ⊗ Z.obj r

def left : fiber (times p Z) a ⟶ fiber p a :=
  pullback.lift (coord (times p Z) a ≫ fst (E.obj r) (Z.obj r)) (aux (times p Z) a)
    (by rw [Category.assoc]; exact pullback.condition (f := (times p Z).app r) (g := SSet.const a))

def back : T p Z a ⟶ fiber (times p Z) a :=
  pullback.lift (CartesianMonoidalCategory.lift (fst (fiber p a) (Z.obj r) ≫ coord p a)
      (snd (fiber p a) (Z.obj r))) (fst _ _ ≫ aux p a) (by
    change _ ≫ fst (E.obj r) (Z.obj r) ≫ p.app r = _
    rw [lift_fst_assoc,Category.assoc,coord,pullback.condition,Category.assoc])

def separate : fiber (times p Z) a ≅ T p Z a where
  hom := CartesianMonoidalCategory.lift (left p Z a)
    (coord (times p Z) a ≫ snd (E.obj r) (Z.obj r))
  inv := back p Z a
  hom_inv_id := by
    apply pullback.hom_ext _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc,back,pullback.lift_fst,Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc,lift_fst,lift_snd,lift_fst_assoc,left,coord,pullback.lift_fst]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,lift_fst,Category.id_comp]
      apply pullback.hom_ext _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc,left,pullback.lift_fst,back,← Category.assoc]
      simp only [coord,pullback.lift_fst,lift_fst]
    · rw [Category.assoc,lift_snd,Category.id_comp,← Category.assoc,back]
      simp only [coord,pullback.lift_fst,lift_snd]

abbrev space (K : SSet.{u}) := coherentNerve.obj K
abbrev objects (K : SSet.{u}) := (space K).obj r

variable (K : SSet.{u}) [K.KanComplex]

theorem kan_left : IsReedyLeftFibration (terminal.from (space K)) := by
  let : K.Quasicategory := inferInstance
  let : HomotopicalAlgebra.IsFibrant ((𝟭 SSet).obj K) := inferInstanceAs K.KanComplex
  have h : (rowZero.obj (space K)).KanComplex :=
    HomotopicalAlgebra.isFibrant_of_fibration (coherentNerveCompRowZeroIso.app K).hom
  exact constant (coherentNerve_completeSegal_conditions_of_quasicategory K) h

variable {C : Type u} [SmallCategory C] {F : SetFamily C} {b : C}
  (ρ : Names b F) (c : C)

abbrev coefficient (F : SetFamily C) := times (onFunctor (drop F)) (space K)

def identify : fiber (coefficient K F) (vertex C c) ≅
    (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj (F.el c) ⊗ objects K :=
  separate _ _ _ ≪≫ whiskerRightIso (Evaluation.fiberIso ρ c).symm _

include ρ in
theorem leftCoefficient : IsReedyLeftFibration (coefficient K F) :=
  comp (baseChange _ (kan_left K)) ρ.left

/-- The target keeps the object space of the coherent nerve in full. -/
abbrev read : verticalSliceMappingSpace (coefficient K F)
    (covariantRepresentableProjection (diagram C) (vertex C c)) ⟶
    (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj (F.el c) ⊗ objects K :=
  covariantYonedaEvaluation (coefficient K F) (vertex C c) ≫ (identify K ρ c).hom

theorem transfer : (MorphismProperty.monomorphisms SSet).rlp (read K ρ c) :=
  (MorphismProperty.monomorphisms SSet).rlp.comp_mem _ _
    (RelativeYoneda.join _ (complete C) (leftCoefficient K ρ))
    (MorphismProperty.rlp_of_isIso _ _)

end
end RSTT.ClassifyingDiagram.Higher
