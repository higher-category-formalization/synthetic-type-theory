import TriangulatedModel.CurriedPushout

/-!
# The named pushout and its two injections as split functions

Apply each function at the corresponding input map on the
comprehension of the common domain. The resulting two terms
compute to the endpoints of the original cylinder after coding.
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

namespace Primitive.Constructors
open Context
abbrev center := Arrows.domain Spans.domain.{u}
abbrev leftName := Spans.result Spans.firstCode.{u}
abbrev rightName := Spans.result Spans.secondCode.{u}
abbrev pushout := Context.code Spans.code.{u}
abbrev target := decode pushout.{u}

variable (x : Spans.base.{u} ⟶ U) (n : Spans.fiber x ⟶ Q.q)

abbrev T := target.{u}.pull center.projection

def branch : (Arrows.output x Spans.code).Value :=
  ⟨n.left ≫ Spans.pushout.classify,by
    change (_ ≫ _) ≫ Universe.generic = (Spans.fiber x).hom ≫ Spans.code
    rw [Category.assoc,Spans.decoded.w,← Category.assoc]
    exact congrArg (· ≫ Spans.code) (Over.w n)⟩

def inject : (Arrows.arr x Spans.code).Value :=
  (Arrows.domain x).lam _ (branch x n)

abbrev left := inject leftName.{u} (inl Spans.f Spans.g Q)
abbrev right := inject rightName.{u} (inr Spans.f Spans.g Q)

variable (v : Spans.fiber Spans.domain ⟶ Spans.fiber x)

def arg : ((Arrows.domain x).pull center.projection).Value :=
  ⟨v.left ≫ Spans.tag x,by
    change (_ ≫ _) ≫ Universe.generic = (Spans.fiber Spans.domain).hom ≫ x
    rw [Category.assoc,Spans.tag,← pullback.condition,← Category.assoc]
    exact congrArg (· ≫ x) (Over.w v)⟩

theorem graph :
    ((Arrows.domain x).pull center.projection).graph (arg x v) ≫
      (Arrows.domain x).lift center.projection = v.left := by
  apply (Arrows.domain x).square.hom_ext
  · rw [Category.assoc,Family.lift_coord,Family.graph_coord]
    rfl
  · rw [Category.assoc,Family.lift_projection,Family.graph_projection_assoc]
    exact (Over.w v).symm

def application :=
  ((Arrows.domain x).pull center.projection).app
    ((Arrows.output x Spans.code).pull ((Arrows.domain x).lift center.projection))
    ((Arrows.domain x).change _ (inject x n) center.projection) (arg x v)

theorem application_value :
    (application x n v).val = v.left ≫ n.left ≫ Spans.pushout.classify := by
  rw [application,Family.app,Family.body_change,inject,Family.beta]
  dsimp only [substitute]
  rw [← Category.assoc,graph]
  rfl

def endpoint : T.{u}.Value :=
  ⟨(application x n v).val,by
    rw [application_value]
    change (_ ≫ _ ≫ _) ≫ Universe.generic = (Spans.fiber Spans.domain).hom ≫ Spans.code
    rw [Category.assoc,Category.assoc,Spans.decoded.w,← Category.assoc n.left,
      show n.left ≫ Spans.pushout.replacement.q.hom = _ from Over.w n,← Category.assoc,Over.w]⟩

abbrev start := endpoint leftName.{u} (inl Spans.f Spans.g Q) Spans.f
abbrev finish := endpoint rightName.{u} (inr Spans.f Spans.g Q) Spans.g

theorem start_value :
    start.{u}.val = src Spans.f Spans.g Q ≫ Spans.pushout.classify :=
  (application_value _ _ _).trans (Category.assoc _ _ _).symm

theorem finish_value :
    finish.{u}.val = tgt Spans.f Spans.g Q ≫ Spans.pushout.classify :=
  (application_value _ _ _).trans (Category.assoc _ _ _).symm

end Primitive.Constructors
end HomotopyPushout
end RSTT.Triangulated
