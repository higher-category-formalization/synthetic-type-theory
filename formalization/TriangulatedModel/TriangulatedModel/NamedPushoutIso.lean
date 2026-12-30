import TriangulatedModel.NamedPushoutContext

/-! # Both changes of parameter preserve the full context -/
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


namespace HomotopyPushout
open Universe Universe.Split
variable {B : Cubes.{u+1}} {A X Y Z : Over B}

open Branches Transport

namespace Primitive.Motives
open Context

open Constructors

theorem e_iso : IsIso e.{u} := by
  have h : IsPullback e.{u} glueType.projection paths.hom (𝟙 _) := by
    refine IsPullback.of_right ?_ (e_over.trans (Category.comp_id _).symm) glue_square
    rw [e_tag,Category.id_comp]
    exact glueType.square
  exact h.isIso_fst_of_isIso

theorem joint_iso : IsIso joint.{u} := joint_square.isIso_fst_of_isIso e_iso

theorem selected_iso : IsIso selectedArg.{u} := by
  have sq : IsPullback bodyParam.{u} applied.projection proj choice.left := by
    have h := (D.{u}.lift_square chosen).paste_horiz joint_square
    unfold chosen at h
    rw [e_chosen] at h
    exact h
  have h : IsPullback selectedArg.{u} applied.projection
      (pullback.fst choice.{u}.left proj.{u}) (𝟙 _) := by
    refine IsPullback.of_right ?_
      (show selectedArg.{u} ≫ pullback.fst _ _ = applied.projection ≫ 𝟙 _ from
        (pullback.lift_fst _ _ _).trans (Category.comp_id _).symm)
      (IsPullback.of_hasPullback choice.{u}.left proj).flip
    change IsPullback (selectedArg.{u} ≫ selected.hom) _ _ _
    rw [selection,Category.id_comp]
    exact sq
  exact h.isIso_fst_of_isIso

end Primitive.Motives
end HomotopyPushout
end RSTT.Triangulated
