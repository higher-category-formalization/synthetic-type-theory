import TriangulatedModel.MapNames
import TriangulatedModel.NamedPushout

/-!
# Pushout formation and injections in an arbitrary context

The span is classified from the actual function terms. The maps
into the universe and both injections commute with substitution.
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

def name : Γ ⟶ Spans.base.{u} :=
  pullback.lift (Arrows.classify x y f) (Arrows.classify x z g)
    ((Arrows.classify_src _ _ _).trans (Arrows.classify_src _ _ _).symm)

@[reassoc] theorem first : name x y z f g ≫ Spans.firstCode = Arrows.classify x y f :=
  pullback.lift_fst _ _ _

@[reassoc] theorem second : name x y z f g ≫ Spans.secondCode = Arrows.classify x z g :=
  pullback.lift_snd _ _ _

theorem source_name : name x y z f g ≫ Spans.domain = x := by
  rw [Spans.domain,first_assoc,Arrows.classify_src]

theorem left_name : name x y z f g ≫ Constructors.leftName = y := by
  rw [Constructors.leftName,Spans.result,first_assoc,Arrows.classify_tgt]

theorem right_name : name x y z f g ≫ Constructors.rightName = z := by
  rw [Constructors.rightName,Spans.result,second_assoc,Arrows.classify_tgt]

def pushout : (universeType Γ).Value := code (name x y z f g ≫ Spans.code)

private theorem rename {Γ : Cubes.{u+1}} {a b : Γ ⟶ Universe.U.{u}}
    (e : a = b) (r : Γ ⟶ Universe.U.{u}) :
    (Arrows.arr a r).name = (Arrows.arr b r).name := by subst b; rfl

private def input (x : Γ ⟶ Universe.U.{u}) (n : Γ ⟶ Spans.base.{u})
    (a : Spans.base.{u} ⟶ Universe.U.{u}) (e : n ≫ a = x)
    (i : (Arrows.arr a Spans.code).Value) :
    (Arrows.arr x (n ≫ Spans.code)).Value :=
  ⟨n ≫ i.val,by
    change (n ≫ i.val) ≫ (Arrows.arr a Spans.code).d.p = _
    rw [Category.assoc,i.2,← Arrows.arr_name]
    exact rename e _⟩

def left : (Arrows.arr y (pushout x y z f g).val).Value :=
  input y (name x y z f g) _ (left_name _ _ _ _ _) Constructors.left

def right : (Arrows.arr z (pushout x y z f g).val).Value :=
  input z (name x y z f g) _ (right_name _ _ _ _ _) Constructors.right

variable (k : Δ ⟶ Γ)
abbrev spanAt := name (k ≫ x) (k ≫ y) (k ≫ z)
  (Arrows.substituteMap x y f k) (Arrows.substituteMap x z g k)

theorem name_change : spanAt x y z f g k = k ≫ name x y z f g := by
  apply pullback.hom_ext
  · change spanAt x y z f g k ≫ Spans.firstCode = (k ≫ _) ≫ Spans.firstCode
    rw [spanAt,first,Category.assoc,first,Arrows.classify_change]
  · change spanAt x y z f g k ≫ Spans.secondCode = (k ≫ _) ≫ Spans.secondCode
    rw [spanAt,second,Category.assoc,second,Arrows.classify_change]

theorem pushout_change :
    pushout (k ≫ x) (k ≫ y) (k ≫ z) (Arrows.substituteMap x y f k) (Arrows.substituteMap x z g k) =
      change (pushout x y z f g) k := by
  apply Subtype.ext
  change spanAt x y z f g k ≫ Spans.code = k ≫ name x y z f g ≫ Spans.code
  rw [name_change,Category.assoc]

theorem left_change :
    (left (k ≫ x) (k ≫ y) (k ≫ z) (Arrows.substituteMap x y f k)
      (Arrows.substituteMap x z g k)).val = k ≫ (left x y z f g).val := by
  change spanAt x y z f g k ≫ Constructors.left.val = k ≫ name x y z f g ≫ Constructors.left.val
  rw [name_change,Category.assoc]

theorem right_change :
    (right (k ≫ x) (k ≫ y) (k ≫ z) (Arrows.substituteMap x y f k)
      (Arrows.substituteMap x z g k)).val = k ≫ (right x y z f g).val := by
  change spanAt x y z f g k ≫ Constructors.right.val = k ≫ name x y z f g ≫ Constructors.right.val
  rw [name_change,Category.assoc]

end Context.OpenSpan
end RSTT.Triangulated
