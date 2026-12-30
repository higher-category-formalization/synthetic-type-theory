import TriangulatedModel.MappingGlue
import CubicalReflection.Flat

/-!
# Enriched universal property of simplicial reflection

After restriction the Leibniz tensor of the resolution unit with any
mono is a Reedy trivial cofibration. By adjunction this tests the
internal hom in cubical spaces, including its version for relative
extension along any embedded Reedy fibration.
-/
open CategoryTheory Limits MonoidalCategory MonoidalClosed
open TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Simplicial
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
attribute [local instance] kanQuillenModelCategory

variable {A B X Y : Cubes.{u}} {i : A ⟶ B} {j : X ⟶ Y}

def restricted (P : (curriedTensor Cubes.{u}).PushoutObjObj i j) :
    (curriedTensor Simplices.{u}).PushoutObjObj (restrict.map i) (restrict.map j) where
  pt := restrict.obj P.pt
  inl := restrict.map P.inl
  inr := restrict.map P.inr
  isPushout := restrict.map_isPushout P.isPushout
  ι := restrict.map P.ι
  inl_ι := (restrict.map_comp _ _).symm.trans (congrArg restrict.map P.inl_ι)
  inr_ι := (restrict.map_comp _ _).symm.trans (congrArg restrict.map P.inr_ι)

theorem mixed_restrict (R : Resolution A) [Mono j]
    (P : (curriedTensor Cubes.{u}).PushoutObjObj R.unit j) :
    trivialCofibrations _ (restrict.map P.ι) := by
  have := R.unit_mono
  have := R.unit_weak
  have : Mono (restrict.map j) := (NatTrans.mono_iff_mono_app _).mpr
    (fun d => (NatTrans.mono_iff_mono_app _).mp ‹Mono j› (Shape.incl.op.obj d))
  exact mixed (restricted P)

theorem reflection_relative (R : Resolution A) {E T : Simplices.{u}} {p : E ⟶ T}
    [Fibration p] (P : internalHom.PullbackObjObj R.unit (embed.map p)) :
    trivialFibrations _ P.π := by
  rw [← cofibrations_rlp]
  intro K L j hj
  have := (cof_iff _).mp ((cofibration_iff _).mpr hj)
  let Q := Functor.PushoutObjObj.ofHasPushout (curriedTensor Cubes.{u}) R.unit j
  exact (ParametrizedAdjunction.hasLiftingProperty_iff internalHomAdjunction₂ Q P).mp
    ((inclusion.hasLiftingProperty_iff Q.ι p).mp
      (MorphismProperty.hasLiftingProperty_of_wfs _ _ (mixed_restrict R Q) (mem_fibrations p)))

theorem reflection (R : Resolution X) (T : Simplices.{u}) [IsFibrant T] :
    trivialFibrations _ ((pre R.unit).app (embed.obj T)) := by
  rw [← cofibrations_rlp]
  intro K L j hj
  have := (cof_iff _).mp ((cofibration_iff _).mpr hj)
  let Q := Functor.PushoutObjObj.ofHasPushout (curriedTensor Cubes.{u}) R.unit j
  apply (ParametrizedAdjunction.hasLiftingProperty_iff internalHomAdjunction₂ Q
    (terminalProblem R.unit (embed.obj T))).mp
  have := (inclusion.hasLiftingProperty_iff Q.ι (terminal.from T)).mp
    (MorphismProperty.hasLiftingProperty_of_wfs _ _ (mixed_restrict R Q)
      (mem_fibrations (terminal.from T)))
  have := inclusion.{u}.isRightAdjoint
  have ht := terminalIsTerminal.isTerminalObj embed.{u} _
  constructor
  intro a b _
  have s : CommSq a Q.ι (embed.map (terminal.from T)) (ht.from _) := ⟨ht.hom_ext _ _⟩
  exact CommSq.HasLift.mk' ⟨s.lift,s.fac_left,terminalIsTerminal.hom_ext _ _⟩

end RSTT.Triangulated.Simplicial
