import TriangulatedModel.OpenSpan

/-!
# Weakening and instantiation of the pushout primitive

Pick the curried operation once in the empty semantic context.
The primitive in an open context is its weakening. Instantiating
the five binders along an arbitrary span map uses this same term.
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



namespace Context.OpenSpan
open HomotopyPushout HomotopyPushout.Primitive
variable {Γ Δ : Cubes.{u+1}} (x y z : Γ ⟶ Universe.U.{u})
    (f : (Arrows.arr x y).Value) (g : (Arrows.arr x z).Value)

def primitiveType (Γ : Cubes.{u+1}) : Context.Family Γ :=
  (Motives.signature (⊤_ Cubes.{u+1})).pull (terminal.from Γ)

def primitive (Γ : Cubes.{u+1}) : (primitiveType Γ).Value :=
  substitute (Motives.pushElim (⊤_ Cubes.{u+1})) (terminal.from Γ)

theorem primitiveType_change (k : Δ ⟶ Γ) :
    primitiveType Δ = (primitiveType Γ).pull k := by
  let T := Motives.signature (⊤_ Cubes.{u+1})
  exact congrArg (Context.Family.mk T.d)
    ((congrArg (· ≫ T.name) (terminalIsTerminal.hom_ext
      (terminal.from Δ) (k ≫ terminal.from Γ))).trans (Category.assoc _ _ _))

theorem primitive_change (k : Δ ⟶ Γ) :
    (primitive Δ).val = k ≫ (primitive Γ).val := by
  let op := Motives.pushElim (⊤_ Cubes.{u+1})
  exact (congrArg (· ≫ op.val) (terminalIsTerminal.hom_ext
    (terminal.from Δ) (k ≫ terminal.from Γ))).trans (Category.assoc _ _ _)

abbrev instances := Motives.type.pull (name x y z f g)

def instantiate : (instances x y z f g).Value :=
  Inputs.applyAt (⊤_ Cubes.{u+1}) Motives.type (name x y z f g) (terminal.from Γ)
    (Motives.pushElim _)

theorem compute :
    instantiate x y z f g = substitute Motives.term (name x y z f g) :=
  Motives.beta _ _ _

theorem instance_change (k : Δ ⟶ Γ) :
    (instantiate (k ≫ x) (k ≫ y) (k ≫ z) (Arrows.substituteMap x y f k)
      (Arrows.substituteMap x z g k)).val = k ≫ (instantiate x y z f g).val := by
  rw [compute,compute]
  change spanAt x y z f g k ≫ Motives.term.val = k ≫ name x y z f g ≫ Motives.term.val
  rw [name_change,Category.assoc]

abbrev paths := Constructors.glueType.pull (name x y z f g)
abbrev proof := Motives.body.pull (Constructors.glueType.lift (name x y z f g))
abbrev pair := (paths x y z f g).sigma (proof x y z f g)
abbrev applied : (pair x y z f g).Value :=
  Motives.appliedSum (⊤_ Cubes.{u+1}) (name x y z f g) (terminal.from Γ)

theorem glue_component :
    (Constructors.glueType.pull (name x y z f g)).first
      (Motives.body.pull (Constructors.glueType.lift (name x y z f g))) (applied x y z f g) =
        substitute Constructors.glue (name x y z f g) := Motives.first _ _ _

theorem proof_component :
    ((Constructors.glueType.pull (name x y z f g)).second
      (Motives.body.pull (Constructors.glueType.lift (name x y z f g))) (applied x y z f g)).val =
        name x y z f g ≫ Motives.lambda.val := Motives.second _ _ _

end Context.OpenSpan
end RSTT.Triangulated
