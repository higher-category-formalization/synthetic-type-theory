import TriangulatedModel.NamedPushoutIso

/-!
# Dependent sum on the coded gluing and function types

The proof family is the internal isEquiv for the specific restriction,
pulled back by the comparison of the two contexts. Both variables now
use split function types over their actual decoded domains.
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


namespace HomotopyPushout
open Universe Universe.Split
variable {B : Cubes.{u+1}} {A X Y Z : Over B}

open Branches Transport

namespace Primitive.Motives
open Context

open Constructors

abbrev restriction := VariableGlue.restriction Spans.f.{u} Spans.g Q
abbrev isEquiv := Fibers.proof restriction.{u}

def predicate : Context.Family D.{u}.total :=
  ⟨⟨_,_,isEquiv,VariableGlue.evidence_fib Spans.f Spans.g Q⟩,joint⟩

abbrev body := D.{u}.pi predicate
abbrev type := glueType.{u}.sigma body
abbrev result := predicate.{u}.pull (D.lift chosen)

theorem at_selected :
    ∃ h, h ≫ isEquiv.{u} = selected.hom :=
  VariableGlue.selected_inhabited Spans.f Spans.g Q

def witness : result.{u}.Value :=
  ⟨selectedArg ≫ at_selected.choose,by
    change (selectedArg ≫ at_selected.choose) ≫ isEquiv.{u} = bodyParam
    rw [Category.assoc,at_selected.choose_spec,selection]⟩

abbrev lambda := applied.{u}.lam result witness
def component : (body.{u}.pull chosen).Value :=
  ⟨lambda.val,lambda.2.trans (D.encode_pull predicate chosen)⟩

def term : type.{u}.Value := glueType.pack body Constructors.glue component

theorem first_beta : glueType.{u}.first body term = Constructors.glue :=
  Context.Family.first_beta _ _ _ _

theorem second_beta : (glueType.{u}.second body term).val = lambda.val :=
  Context.Family.second_beta _ _ _ _

theorem at_motive (v : applied.{u}.Value) :
    (applied.app result lambda v).val = applied.graph v ≫ selectedArg ≫ at_selected.choose := by
  rw [lambda,Context.Family.app_beta]
  rfl

theorem proves (v : applied.{u}.Value) :
    (applied.app result lambda v).val ≫ isEquiv =
      applied.graph v ≫ bodyParam := by
  rw [at_motive,Category.assoc,Category.assoc,at_selected.choose_spec,selection]

theorem change (k : B ⟶ Spans.base.{u}) :
    (glueType.pull k).pack (body.pull (glueType.lift k)) (substitute Constructors.glue k)
      (glueType.secondChange body Constructors.glue component k) =
        glueType.sumChange body term k :=
  glueType.pack_pull _ _ _ _

end Primitive.Motives
end HomotopyPushout
end RSTT.Triangulated
