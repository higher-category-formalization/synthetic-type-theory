import CubicalReflection.Transpose

/-! Descent of the witness test along weak equivalences of parameters.
It makes the subobject of accepted names a fibration. -/

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen
namespace TinyInterval.Derived
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local instance kanForTests : ModelCategory SSet.{u} := kanQuillenModelCategory

theorem proper : IsRightProper Cubes.{u} :=
  isRightProper_diagramModel model (classes Shapeᵒᵖ).weak
    ((classes Shapeᵒᵖ).fib ▸ injectiveFibrations_le_projectiveFibrations Shapeᵒᵖ SSet.{u})
    KanModelStructure.rightProper

namespace Test
variable {E B X Y : Cubes.{u}} (p : E ⟶ B) [Fibration p]

theorem descent (i : X ⟶ Y) [WeakEquivalence i] (b : Y ⟶ B)
    (h : Good p (i ≫ b)) : Good p b := by
  have h₁ := ((mem_trivialFibrations_iff _).mp ((good_iff p _).mp h)).2
  have h₂ : Fibration (pullback.snd p b) :=
    (fibration_iff _).mpr ((fibrations _).of_isPullback (.of_hasPullback _ _) (mem_fibrations p))
  have sq := IsPullback.of_right' (IsPullback.of_hasPullback p (i ≫ b))
    (IsPullback.of_hasPullback p b)
  have := (isRightProper_iff _).mp proper sq.flip h₂ inferInstance
  rw [good_iff,mem_trivialFibrations_iff]
  exact ⟨h₂, weakEquivalence_of_precomp_of_fac sq.w⟩

theorem names_fibration : Fibration (forget p) := by
  rw [fibration_iff,← trivialCofibrations_rlp]
  intro X Y i hi
  have := ((mem_trivialCofibrations_iff _).mp hi).2
  constructor
  intro a b sq
  have k := good p a
  rw [sq.w] at k
  let d := name p (descent p i b k)
  refine ⟨⟨⟨d,?_,rfl⟩⟩⟩
  exact (cancel_mono (forget p)).mp ((Category.assoc _ _ _).trans sq.w.symm)

end Test

namespace Tiny
variable (n : ℕ) {E U X : Cubes.{u}} (p : E ⟶ (P n).obj U) [Fibration p]

theorem accepted_fibration : Fibration (forget n p) := by
  have := Test.names_fibration p
  exact fibration n _

theorem accepted_fibrant [IsFibrant U] : IsFibrant (accepted n p) := by
  have := accepted_fibration n p
  have : IsFibrant ((𝟭 Cubes).obj U) := ‹IsFibrant U›
  exact isFibrant_of_fibration (forget n p)

theorem witnesses (b : X ⟶ U) (h : Test.OnCubes p ((P n).map b)) :
    trivialFibrations _ (pullback.snd (witness n p) b) := by
  rw [← cofibrations_rlp]
  intro K L i hi
  have := (cof_iff _).mp ((cofibration_iff _).mpr hi)
  constructor
  intro a l sq
  have k : Test.OnCubes p ((P n).map (l ≫ b)) := by
    rw [Functor.map_comp]
    intro m d x
    rw [NatTrans.comp_app,← Category.assoc]
    exact h m d _
  obtain ⟨c,hc,e⟩ := relative n p i (l ≫ b) k (a ≫ pullback.fst _ _) (by
    rw [Category.assoc,pullback.condition,← Category.assoc,sq.w,Category.assoc])
  refine ⟨⟨⟨pullback.lift c l e, ?_,pullback.lift_snd ..⟩⟩⟩
  apply pullback.hom_ext
  · rw [Category.assoc,pullback.lift_fst,hc]
  · rw [Category.assoc,pullback.lift_snd,sq.w]

theorem universal : trivialFibrations _ (pullback.snd (witness n p) (forget n p)) :=
  witnesses n p _ ((classification n p _).mp ⟨𝟙 _,Category.id_comp _⟩)

theorem exists_witness (b : X ⟶ U) (h : Test.OnCubes p ((P n).map b)) :
    ∃ c : X ⟶ Witness n p, c ≫ witness n p = b := by
  let q := pullback.snd (witness n p) b
  have hc : Mono (initial.to X) := by
    rw [NatTrans.mono_iff_mono_app]
    intro i
    exact (initialIsInitial.isInitialObj ((evaluation Shapeᵒᵖ SSet.{u}).obj i) _).mono_from _
  have := (cof_iff _).mpr hc
  have : HasLiftingProperty (initial.to X) q :=
    MorphismProperty.hasLiftingProperty_of_wfs _ _ (mem_cofibrations _) (witnesses _ _ _ h)
  let sq : CommSq (initial.to _) (initial.to X) q (𝟙 X) := ⟨Subsingleton.elim _ _⟩
  exact ⟨sq.lift ≫ pullback.fst _ _, by
    rw [Category.assoc,pullback.condition,← Category.assoc,sq.fac_right,Category.id_comp]⟩

end Tiny
end
end TinyInterval.Derived
