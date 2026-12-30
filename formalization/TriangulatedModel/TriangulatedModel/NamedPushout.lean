import TriangulatedModel.NamedPushoutSum

/-!
# The named pushout operation

The five inputs and both binders in the output are split products
or sums in the same model. Substituting the body at an arbitrary
span recovers the selected section of the gluing and proof family.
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

namespace Primitive.Inputs
open Context
variable (Γ : Cubes.{u+1}) (R : Context.Family Spans.base.{u})

abbrev signatureOf := (source Γ).pi ((left Γ).pi ((right Γ).pi
  ((first Γ).pi ((second Γ).pi (R.pull (names Γ))))))

def openAt : (signatureOf Γ R).Value ≃ (R.pull (names Γ)).Value :=
  (functions (source Γ) _).trans ((functions (left Γ) _).trans
    ((functions (right Γ) _).trans ((functions (first Γ) _).trans
      (functions (second Γ) (R.pull (names Γ))))))

def abstractAt (r : R.Value) : (signatureOf Γ R).Value :=
  (openAt Γ R).symm (substitute r (names Γ))

variable (z : B ⟶ Spans.base.{u}) (k : B ⟶ Γ)

def applyAt (op : (signatureOf Γ R).Value) : (R.pull z).Value :=
  ⟨insert Γ z k ≫ (openAt Γ R op).val,by
    change (_ ≫ _) ≫ (R.pull (names Γ)).d.p = z ≫ R.name
    rw [Category.assoc,(openAt Γ R op).2]
    exact insert_names_assoc Γ z k _⟩

theorem applyAt_beta (r : R.Value) :
    applyAt Γ R z k (abstractAt Γ R r) = substitute r z := by
  apply Subtype.ext
  change insert Γ z k ≫ (openAt Γ R (abstractAt Γ R r)).val = z ≫ r.val
  rw [abstractAt,Equiv.apply_symm_apply]
  exact insert_names_assoc Γ z k _

theorem applyAt_change {C : Cubes.{u+1}} (op : (signatureOf Γ R).Value) (j : C ⟶ B) :
    (applyAt Γ R (j ≫ z) (j ≫ k) op).val = j ≫ (applyAt Γ R z k op).val :=
  (congrArg (· ≫ (openAt Γ R op).val) (insert_change Γ z k j)).symm.trans
    (Category.assoc _ _ _)

end Primitive.Inputs

namespace Primitive.Motives
open Constructors Context
variable (Γ : Cubes.{u+1}) (z : B ⟶ Spans.base.{u}) (k : B ⟶ Γ)

abbrev signature := Inputs.signatureOf Γ type

def pushElim : (signature Γ).Value := Inputs.abstractAt Γ type term

theorem beta : Inputs.applyAt Γ type z k (pushElim Γ) = substitute term z :=
  Inputs.applyAt_beta Γ type z k term

def appliedSum : ((glueType.pull z).sigma (body.pull (glueType.lift z))).Value :=
  ⟨(Inputs.applyAt Γ type z k (pushElim Γ)).val,
    (Inputs.applyAt Γ type z k (pushElim Γ)).2.trans (glueType.encode_pull body z).symm⟩

theorem components : appliedSum Γ z k = glueType.sumChange body term z := by
  apply Subtype.ext
  change (Inputs.applyAt Γ type z k (pushElim Γ)).val = z ≫ term.val
  rw [beta]
  rfl

theorem first :
    (glueType.pull z).first (body.pull (glueType.lift z)) (appliedSum Γ z k) =
      substitute Constructors.glue z := by
  rw [components,Context.Family.first_pull,first_beta]

theorem second :
    ((glueType.pull z).second (body.pull (glueType.lift z)) (appliedSum Γ z k)).val =
      z ≫ lambda.val := by
  rw [components,Context.Family.second_pull,second_beta]

end Primitive.Motives
end HomotopyPushout
end RSTT.Triangulated
