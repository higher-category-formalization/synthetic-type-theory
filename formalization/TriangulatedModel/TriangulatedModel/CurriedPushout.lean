import TriangulatedModel.SpanBinders

/-!
# The pushout rule as an iterated split function

The body over the telescope of five binders is the pullback of the
split sum over gluing paths. Opening all abstractions and substituting
a span agrees with the operation on the grouped context.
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
variable (Γ : Cubes.{u+1})

def functions {K : Cubes.{u+1}} (D : Context.Family K) (E : Context.Family D.total) :
    (D.pi E).Value ≃ E.Value :=
  ⟨D.body E,D.lam E,D.eta E,D.beta E⟩

abbrev result := Primitive.fiber.pull (names Γ)
abbrev fourth := (second Γ).pi (result Γ)
abbrev third := (first Γ).pi (fourth Γ)
abbrev two := (right Γ).pi (third Γ)
abbrev one := (left Γ).pi (two Γ)
abbrev type := (source Γ).pi (one Γ)

def openBinders : (type Γ).Value ≃ (result Γ).Value :=
  (functions (source Γ) (one Γ)).trans
    ((functions (left Γ) (two Γ)).trans
      ((functions (right Γ) (third Γ)).trans
        ((functions (first Γ) (fourth Γ)).trans
          (functions (second Γ) (result Γ)))))

def curried : (type Γ).Value :=
  (openBinders Γ).symm (substitute Primitive.value (names Γ))

theorem beta :
    (second Γ).body (result Γ) ((first Γ).body (fourth Γ) ((right Γ).body (third Γ)
      ((left Γ).body (two Γ) ((source Γ).body (one Γ) (curried Γ))))) =
      substitute Primitive.value (names Γ) :=
  (openBinders Γ).apply_symm_apply _

variable {Δ Θ : Cubes.{u+1}} (z : Δ ⟶ Spans.base.{u}) (k : Δ ⟶ Γ)

def evaluate (op : (type Γ).Value) : (Primitive.fiber.pull z).Value :=
  ⟨insert Γ z k ≫ (openBinders Γ op).val,by
    change (_ ≫ _) ≫ (result Γ).d.p = z ≫ Primitive.fiber.name
    rw [Category.assoc,(openBinders Γ op).2]
    exact insert_names_assoc Γ z k _⟩

theorem apply_curried :
    evaluate Γ z k (curried Γ) = substitute Primitive.value z := by
  apply Subtype.ext
  change insert Γ z k ≫ (openBinders Γ (curried Γ)).val = z ≫ Primitive.value.val
  rw [curried,Equiv.apply_symm_apply]
  exact insert_names_assoc Γ z k _

theorem grouped :
    (evaluate Γ z k (curried Γ)).val =
      ((spanType Δ).app (motive Δ) (operation Δ) (spanTerm Δ z)).val := by
  rw [apply_curried,Primitive.beta]
  rfl

theorem evaluate_change (op : (type Γ).Value) (h : Θ ⟶ Δ) :
    (evaluate Γ (h ≫ z) (h ≫ k) op).val = h ≫ (evaluate Γ z k op).val := by
  exact ((congrArg (· ≫ (openBinders Γ op).val) (insert_change Γ z k h)).symm.trans
    (Category.assoc _ _ _))

end Primitive.Inputs
end HomotopyPushout
end RSTT.Triangulated
