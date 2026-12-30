import ReedyYoneda
import ReedyModel.General
import HigherToposTheory.Chapter1.GeometricKanLifting

/-! Kan lifting for restrictions in the vertical slice. -/
open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty Opposite
open HigherToposTheory HigherToposTheory.BisimplicialReedy
open LeanFormalizations.CompleteSegalSpaces
open ReedySliceRestriction YonedaArrowComparison
open scoped Simplicial SSet.modelCategoryQuillen

namespace RSTT.Simplicial.Split.RelativeYoneda
open VerticalSlice
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {A B E X : BisimplicialSet.{u}} {K L : SSet.{u}}
local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

theorem restriction_fibration (i : A ⟶ B) [Mono i] {p : E ⟶ X}
    (hp : IsReedyFibration p) (f : B ⟶ X) : Fibration (restriction i p f) := by
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro K L j hj
  let : Mono j := (SSet.modelCategoryQuillen.cofibration_iff j).mp ((cofibration_iff _).mpr hj.1)
  let : Mono (parameterMap j) := mono_parameterMap j
  let s := Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet) i (parameterMap j)
  apply hasLiftingProperty_restriction i p f j s
  have h := Transfer.Reedy.trivial_product s (.inr (fun _ => hj.2))
  exact (injectiveFibrations_iff_boundaryMatching _).mpr hp _ ⟨fun d => (h d).1, fun d => (h d).2⟩

open CartesianMonoidalCategory (snd fst)
variable (p : E ⟶ X) (z : vertexObject ⟶ X)

abbrev pointFiber := pullback (p.app (op ⦋0⦌)) (verticalPoint z)
abbrev atPoint := verticalSlicePointEvaluation p z (𝟙 _)

theorem over_point (s : K ⟶ pointFiber p z) :
    (verticalParameterHomEquiv K E).symm (s ≫ pullback.fst _ _) ≫ p =
      vertexObjectIsTerminal.from _ ≫ z := by
  apply (verticalParameterHomEquiv K X).injective
  rw [in_base, Equiv.apply_symm_apply, Category.assoc, pullback.condition, in_base]
  unfold verticalPoint
  simp only [← Category.assoc]
  congr 1
  exact (SSet.stdSimplex.isTerminalObj₀.ofIso verticalPointIso).hom_ext _ _

def back : pointFiber p z ⟶ verticalSliceMappingSpace p z :=
  (verticalSliceMappingSpaceHomEquiv p z _).symm
    ⟨snd _ _ ≫ (verticalParameterHomEquiv _ E).symm ((𝟙 (pointFiber p z)) ≫ pullback.fst _ _),by
      rw [Category.assoc,over_point,← Category.assoc]
      exact congrArg (· ≫ z) (vertexObjectIsTerminal.hom_ext _ _)⟩

theorem back_family :
    family p z (back p z) =
      snd _ _ ≫ (verticalParameterHomEquiv _ E).symm (pullback.fst _ _) := by
  have h := congrArg Subtype.val ((verticalSliceMappingSpaceHomEquiv p z _).apply_symm_apply
    (show { t : vertexObject ⊗ verticalParameter (pointFiber p z) ⟶ E //
      t ≫ p = fst _ _ ≫ z } from
      ⟨snd _ _ ≫ (verticalParameterHomEquiv _ E).symm ((𝟙 (pointFiber p z)) ≫ pullback.fst _ _),by
        rw [Category.assoc,over_point,← Category.assoc]
        exact congrArg (· ≫ z) (vertexObjectIsTerminal.hom_ext _ _)⟩))
  exact h.trans (by dsimp only; rw [Category.id_comp])

theorem pair_cancel (K : SSet.{u}) :
    snd vertexObject (verticalParameter K) ≫ constantPair (𝟙 vertexObject) K = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · exact vertexObjectIsTerminal.hom_ext _ _
  · simp [constantPair]

theorem point_injective (a b : K ⟶ verticalSliceMappingSpace p z)
    (e : a ≫ atPoint p z = b ≫ atPoint p z) : a = b := by
  have k := congrArg (· ≫ pullback.fst _ _) e
  rw [Category.assoc,Category.assoc,atPoint,slice_at,slice_at] at k
  have l := congrArg (snd vertexObject (verticalParameter K) ≫ ·)
    ((verticalParameterHomEquiv K E).injective k)
  rw [← Category.assoc,← Category.assoc,pair_cancel,Category.id_comp,Category.id_comp] at l
  exact ReedySliceRestriction.hom_ext p z l

theorem point_iso : IsIso (atPoint p z) := by
  have k : back p z ≫ atPoint p z = 𝟙 _ := by
    apply pullback.hom_ext _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc,atPoint,slice_at, Category.id_comp]
    change verticalParameterHomEquiv _ E (_ ≫ family p z (back p z)) = _
    rw [back_family,← Category.assoc,constantPair,CartesianMonoidalCategory.lift_snd,
      Category.id_comp,Equiv.apply_symm_apply]
    rfl
  refine ⟨back p z, ?_, k⟩
  apply point_injective p z
  rw [Category.assoc,k]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem point_factor (f : B ⟶ X) (i : vertexObject ⟶ B) :
    verticalSlicePointEvaluation p f i = restriction i p f ≫ atPoint p (i ≫ f) := by
  apply pullback.hom_ext _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h := restriction_evaluation_fst i p f (𝟙 _)
  rw [Category.assoc]
  exact h.symm

theorem point_fibration {p : E ⟶ X} (hp : IsReedyFibration p)
    (f : B ⟶ X) (i : vertexObject ⟶ B) :
    Fibration (verticalSlicePointEvaluation p f i) := by
  let : Mono i := ⟨fun a b _ => vertexObjectIsTerminal.hom_ext a b⟩
  rw [point_factor,SSet.modelCategoryQuillen.fibration_iff]
  let := point_iso p (i ≫ f)
  exact (SSet.modelCategoryQuillen.J.rlp).comp_mem _ _
    ((SSet.modelCategoryQuillen.fibration_iff _).mp (restriction_fibration i hp f))
    (rlp_of_isIso _ _)

theorem transport {R S T : SSet.{u}} (q : R ⟶ S) (i : S ⟶ T) [IsIso i] (h : Fibration q) :
    Fibration (q ≫ i) :=
  (SSet.modelCategoryQuillen.fibration_iff _).mpr <|
    (SSet.modelCategoryQuillen.J.rlp).comp_mem _ _
      ((SSet.modelCategoryQuillen.fibration_iff _).mp h) (rlp_of_isIso _ _)

variable {p} (a : Vertex X)

theorem arrow_fibration (hp : IsReedyFibration p) : Fibration (arrowEvaluation p a) :=
  transport _ _ (point_fibration hp (target X a) (constantArrowPoint X a))

theorem join_fibration (hp : IsReedyFibration p) : Fibration (covariantYonedaEvaluation p a) :=
  transport _ _ (point_fibration hp (covariantRepresentableProjection X a)
    (covariantRepresentableIdentityMap X a))

/-- Trivial Kan fibration form of the fixed-source theorem, with a Reedy fibrant base. -/
theorem arrow (h : IsReedyFibrant X) (hp : IsReedyLeftFibration p) :
    (monomorphisms SSet).rlp (arrowEvaluation p a) := by
  let := arrow_fibration a hp.1
  exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).mpr
    (External.Native.arrowWeak h hp a)

/-- The HCFP join version with its original strict fiber. -/
theorem join (h : IsCompleteSegalSpaceSpec X) (hp : IsReedyLeftFibration p) :
    (monomorphisms SSet).rlp (covariantYonedaEvaluation p a) := by
  let := join_fibration a hp.1
  exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).mpr
    (External.Native.yonedaWeak h hp a)

end
end RSTT.Simplicial.Split.RelativeYoneda
