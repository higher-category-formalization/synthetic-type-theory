import TriangulatedModel.CylinderRestriction

/-!
# Transport in a dependent display

The context of a path in the base display and an element over
its source retracts onto the reflexive case. The chosen extension
gives transport with an exact reflexivity computation.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


namespace HomotopyPushout.Transport
open MonoidalClosed Identity
variable {B E D : Cubes.{u}} (p : E ⟶ B) (q : D ⟶ E)

abbrev Step := pullback q (Contracts.src p)
abbrev origin := pullback.fst q (Contracts.src p)
abbrev edge := pullback.snd q (Contracts.src p)
abbrev tip := edge p q ≫ Contracts.tgt p

theorem at_source : origin p q ≫ q = edge p q ≫ Contracts.src p :=
  pullback.condition

theorem origin_trivial [Fibration p] : trivialFibrations _ (origin p q) :=
  (trivialFibrations _).of_isPullback (IsPullback.of_hasPullback _ _).flip
    (Contracts.src_trivial p)

theorem refl_src : refl p ≫ Contracts.src p = 𝟙 E := by
  rw [Contracts.src,← Category.assoc,refl_over]
  exact pullback.lift_fst _ _ _

theorem refl_tgt : refl p ≫ Contracts.tgt p = 𝟙 E := by
  rw [Contracts.tgt,← Category.assoc,refl_over]
  exact pullback.lift_snd _ _ _

theorem refl_curve : refl p ≫ curve p = still pathWeight E :=
  (pullback.lift_fst _ _ _).trans (Category.id_comp _)

def reflexive : D ⟶ Step p q :=
  pullback.lift (𝟙 _) (q ≫ refl p) (by
    rw [Category.id_comp,Category.assoc,refl_src,Category.comp_id])

theorem ref_origin : reflexive p q ≫ origin p q = 𝟙 D := pullback.lift_fst _ _ _
theorem ref_edge : reflexive p q ≫ edge p q = q ≫ refl p := pullback.lift_snd _ _ _
theorem ref_tip : reflexive p q ≫ tip p q = q := by
  rw [tip,← Category.assoc,ref_edge,Category.assoc,refl_tgt,Category.comp_id]

theorem section_trivial {T W : Cubes.{u}} {a : T ⟶ W} {r : W ⟶ T}
    (h : trivialFibrations _ r) (e : a ≫ r = 𝟙 _) : trivialCofibrations _ a := by
  have := ((mem_trivialFibrations_iff _).mp h).2
  exact (mem_trivialCofibrations_iff _).mpr
    ⟨(cof_iff _).mpr (mono_of_mono_fac e),weakEquivalence_of_postcomp_of_fac e⟩

theorem ref_trivial [Fibration p] : trivialCofibrations _ (reflexive p q) :=
  section_trivial (origin_trivial p q) (ref_origin p q)

structure Carry where
  val : Step p q ⟶ D
  over : val ≫ q = tip p q
  beta : reflexive p q ≫ val = 𝟙 _

def carry [Fibration p] [Fibration q] : Carry p q := by
  have := MorphismProperty.hasLiftingProperty_of_wfs _ _ (ref_trivial p q) (mem_fibrations q)
  have sq : CommSq (𝟙 D) (reflexive p q) q (tip p q) :=
    ⟨(Category.id_comp _).trans (ref_tip _ _).symm⟩
  exact ⟨sq.lift,sq.fac_right,sq.fac_left⟩

abbrev Frame := pullback (tip p q) q
abbrev frame := pullback.fst (tip p q) q
abbrev endpoint := pullback.snd (tip p q) q
abbrev initialValue := frame p q ≫ origin p q
abbrev route := frame p q ≫ edge p q ≫ curve p

theorem frame_base : frame p q ≫ tip p q = endpoint p q ≫ q := pullback.condition

def stationary : D ⟶ Frame p q :=
  pullback.lift (reflexive p q) (𝟙 D) ((ref_tip p q).trans (Category.id_comp _).symm)

theorem stationary_frame : stationary p q ≫ frame p q = reflexive p q :=
  pullback.lift_fst _ _ _

theorem stationary_end : stationary p q ≫ endpoint p q = 𝟙 _ :=
  pullback.lift_snd _ _ _

theorem stationary_begin : stationary p q ≫ initialValue p q = 𝟙 _ := by
  rw [initialValue,← Category.assoc,stationary_frame,ref_origin]

theorem stationary_route : stationary p q ≫ route p q = q ≫ still pathWeight E := by
  rw [route,← Category.assoc,stationary_frame,← Category.assoc,ref_edge,
    Category.assoc,refl_curve]

end HomotopyPushout.Transport
end RSTT.Triangulated
