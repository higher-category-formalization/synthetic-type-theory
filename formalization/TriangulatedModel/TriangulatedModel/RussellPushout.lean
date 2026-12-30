import TriangulatedModel.Russell

/-!
# Typed application and projections at an open span

These statements use the source terms, with arbitrary variables in
the ambient context, and the corresponding split terms. Computations
commute with arbitrary substitutions on the cubical diagram.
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

abbrev firstTerm := (paths x y z f g).first (proof x y z f g) (applied x y z f g)
abbrev secondTerm := (paths x y z f g).second (proof x y z f g) (applied x y z f g)

theorem application_value :
    (applied x y z f g).val = (instantiate x y z f g).val := rfl

theorem first_value :
    (firstTerm x y z f g).val = name x y z f g ≫ Constructors.glue.val :=
  congrArg Subtype.val (glue_component x y z f g)

theorem second_value :
    (secondTerm x y z f g).val = name x y z f g ≫ Motives.lambda.val :=
  proof_component x y z f g

variable (k : Δ ⟶ Γ)

theorem change_first :
    (firstTerm (k ≫ x) (k ≫ y) (k ≫ z) (Arrows.substituteMap x y f k)
      (Arrows.substituteMap x z g k)).val = k ≫ (firstTerm x y z f g).val := by
  rw [first_value,first_value]
  exact (congrArg (· ≫ Constructors.glue.val) (name_change x y z f g k)).trans
    (Category.assoc _ _ _)

theorem change_second :
    (secondTerm (k ≫ x) (k ≫ y) (k ≫ z) (Arrows.substituteMap x y f k)
      (Arrows.substituteMap x z g k)).val = k ≫ (secondTerm x y z f g).val := by
  rw [second_value,second_value]
  exact (congrArg (· ≫ Motives.lambda.val) (name_change x y z f g k)).trans
    (Category.assoc _ _ _)

end Context.OpenSpan
namespace Context.Russell
open FlatParameters (Env)
open TT (Expr)

variable {X : Cubes.{u+1}} {g : Env} {G : Scope.Frame g X} {a b c f h : Expr}
    {x y z : (universeType X).Value}
    {l : (Arrows.arr x.val y.val).Value} {r : (Arrows.arr x.val z.val).Value}

theorem Elab.openPushout
    (ha : Elab (.tm G a (.univ 0) (universeType X) x))
    (hb : Elab (.tm G b (.univ 0) (universeType X) y))
    (hc : Elab (.tm G c (.univ 0) (universeType X) z))
    (hf : Elab (.tm G f (Expr.fn a b) (Arrows.arr x.val y.val) l))
    (hh : Elab (.tm G h (Expr.fn a c) (Arrows.arr x.val z.val) r)) :
    Elab (.ty G (.two .pushout f h)
      (Context.decode (OpenSpan.pushout x.val y.val z.val l r)) Display.decode_bounded) ∧
    Elab (.tm G (.two .left f h) (Expr.fn b (.two .pushout f h))
      (Arrows.arr y.val (OpenSpan.pushout x.val y.val z.val l r).val)
      (OpenSpan.left x.val y.val z.val l r)) ∧
    Elab (.tm G (.two .right f h) (Expr.fn c (.two .pushout f h))
      (Arrows.arr z.val (OpenSpan.pushout x.val y.val z.val l r).val)
      (OpenSpan.right x.val y.val z.val l r)) ∧
    Elab (.tm G (.one .fst (RawPush.term a b c f h)) (RawPush.pathsAt a b c f h)
      (OpenSpan.paths x.val y.val z.val l r) (OpenSpan.firstTerm x.val y.val z.val l r)) ∧
    Elab (.tm G (.one .snd (RawPush.term a b c f h))
      (Expr.subst 0 (.one .fst (RawPush.term a b c f h)) (RawPush.proofAt a b c f h))
      ((OpenSpan.proof x.val y.val z.val l r).pull
        ((OpenSpan.paths x.val y.val z.val l r).graph (OpenSpan.firstTerm x.val y.val z.val l r)))
      (OpenSpan.secondTerm x.val y.val z.val l r)) := by
  have w := ha.pushout hb hc hf hh
  have op := Elab.pushApply Elab.pushElim ha hb hc hf hh
  exact ⟨w.decode,w.pushLeft hf hh,w.pushRight hf hh,op.fst,op.snd⟩

end Context.Russell
end RSTT.Triangulated
