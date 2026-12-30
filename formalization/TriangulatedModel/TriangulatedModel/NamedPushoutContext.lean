import TriangulatedModel.PushoutMotiveCode

/-! # Context of the named gluing paths and universe-valued functions -/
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
abbrev D := functions.{u}.pull glueType.projection
abbrev parameter := VariableGlue.context Spans.f.{u} Spans.g Q
abbrev proj := VariableGlue.motiveDisplay Spans.f.{u} Spans.g Q
abbrev paths := VariableGlue.paths Spans.f.{u} Spans.g Q
abbrev choice := VariableGlue.choice Spans.f.{u} Spans.g Q

def e : glueType.{u}.total ⟶ paths.left :=
  glue_square.lift glueType.coord glueType.projection glueType.square.w

@[reassoc] theorem e_tag : e.{u} ≫ glueTag = glueType.coord :=
  glue_square.lift_fst _ _ _

@[reassoc] theorem e_over : e.{u} ≫ paths.hom = glueType.projection :=
  glue_square.lift_snd _ _ _

theorem e_chosen : glueType.{u}.graph Constructors.glue ≫ e = choice.left := by
  apply glue_square.hom_ext
  · rw [Category.assoc,e_tag,Context.Family.graph_coord]
    rfl
  · change _ ≫ paths.hom = choice.left ≫ paths.hom
    rw [Category.assoc,e_over,Context.Family.graph_projection]
    exact (Over.w choice).symm

theorem d_name : D.{u}.name = glueType.projection ≫ functions.name := rfl

def d : D.{u}.total ⟶ (Motive.names source).left :=
  square.lift D.coord (D.projection ≫ glueType.projection)
    (D.square.w.trans ((congrArg (D.projection ≫ ·) d_name).trans (Category.assoc _ _ _).symm))

@[reassoc] theorem d_tag : d.{u} ≫ tag = D.coord := square.lift_fst _ _ _

@[reassoc] theorem d_over :
    d.{u} ≫ (Motive.names source).hom = D.projection ≫ glueType.projection :=
  square.lift_snd _ _ _

theorem d_square :
    IsPullback d.{u} D.projection (Motive.names source).hom glueType.projection := by
  refine IsPullback.of_right ?_ d_over square
  rw [d_tag,← d_name]
  exact D.square

def joint : D.{u}.total ⟶ parameter.left :=
  pullback.lift (D.projection ≫ e) d (by rw [Category.assoc,e_over,d_over])

@[reassoc] theorem joint_e : joint.{u} ≫ proj = D.projection ≫ e := pullback.lift_fst _ _ _

@[reassoc] theorem joint_d :
    joint.{u} ≫ second paths (Motive.names source) = d := pullback.lift_snd _ _ _

theorem joint_square : IsPullback joint.{u} D.projection proj e := by
  refine IsPullback.of_right ?_ joint_e
    (IsPullback.of_hasPullback paths.{u}.hom (Motive.names source.{u}).hom).flip
  change IsPullback (joint.{u} ≫ second paths (Motive.names source)) _ _ _
  rw [joint_d,e_over]
  exact d_square

abbrev chosen := glueType.{u}.graph Constructors.glue
abbrev applied := D.{u}.pull chosen
abbrev selected := VariableGlue.selected Spans.f.{u} Spans.g Q
abbrev bodyParam := D.{u}.lift chosen ≫ joint

theorem at_choice : bodyParam.{u} ≫ proj = applied.projection ≫ choice.left := by
  rw [bodyParam,Category.assoc,joint_e,Context.Family.lift_projection_assoc,e_chosen]

def selectedArg : applied.{u}.total ⟶ selected.left :=
  pullback.lift applied.projection bodyParam at_choice.symm

theorem selection : selectedArg.{u} ≫ selected.hom = bodyParam := pullback.lift_snd _ _ _

end Primitive.Motives
end HomotopyPushout
end RSTT.Triangulated
