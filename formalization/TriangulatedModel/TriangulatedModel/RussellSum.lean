import TriangulatedModel.RussellFlat

/-!
# Projections of the binary sum constant in the Russell graph

The codomain of the first injection is the chosen small sum.
Computing the second projection reveals the second pair, whose
first projection is the other injection.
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


namespace Context.Russell
open FlatParameters (Env)
open TT (Expr)
open HomotopyPushout.Binary.Universal

variable {Γ : Cubes.{u+1}} {g : Env} {G : Scope.Frame g Γ} {a b : Expr}
    {x y : (universeType Γ).Value}
    (ha : Elab (.tm G a (.univ 0) (universeType Γ) x))
    (hb : Elab (.tm G b (.univ 0) (universeType Γ) y))

private theorem same {D : Display.{u+1}} {s t : Γ ⟶ D.V}
    {p : (Family.mk D s).Value} {q : (Family.mk D t).Value}
    (h : Elab (.tm G a b (Family.mk D s) p)) (e : p.val = q.val) :
    Elab (.tm G a b (Family.mk D t) q) := by
  have r : s = t := p.2.symm.trans ((congrArg (· ≫ D.p) e).trans q.2)
  subst t
  rw [← Subtype.ext e]
  exact h

include ha hb

theorem Elab.sumLeft :
    Elab (.tm G (.one .fst (RawSum.term a b)) (Expr.fn a (.two .sum a b))
      (lhs x y) (leftTerm x y)) :=
  (Elab.sumApply .sumElim ha hb).fst

theorem Elab.sumTail :
    Elab (.tm G (.one .snd (RawSum.term a b))
      (.bind .sigma (Expr.fn b (.two .sum a b))
        (Expr.subst 1 ((Expr.one .fst (RawSum.term a b)).wk 0) (RawSum.E' a b)))
      ((rhs x y).sigma (last x y)) (secondPair x y)) := by
  rw [← RawSum.tail_eq]
  refine same (D := ((rhs x y).sigma (last x y)).d)
    (s := ((rest x y).pull ((lhs x y).graph (leftTerm x y))).name)
    (t := ((rhs x y).sigma (last x y)).name)
    (p := nextTerm x y) (q := secondPair x y) ?_ (next_value x y)
  exact (Elab.sumApply .sumElim ha hb).snd

theorem Elab.sumRight :
    Elab (.tm G (.one .fst (.one .snd (RawSum.term a b))) (Expr.fn b (.two .sum a b))
      (rhs x y) (rightTerm x y)) :=
  (ha.sumTail hb).fst

theorem Elab.sumEvidence :
    Elab (.tm G (.one .snd (.one .snd (RawSum.term a b)))
      (Expr.subst 0 (.one .fst (.one .snd (RawSum.term a b)))
        (Expr.subst 1 ((Expr.one .fst (RawSum.term a b)).wk 0) (RawSum.E' a b)))
      ((last x y).pull ((rhs x y).graph (rightTerm x y))) (proofTerm x y)) :=
  (ha.sumTail hb).snd

theorem Elab.sumInputs {c d : Expr} {u : (Context.decode x).Value} {v : (Context.decode y).Value}
    (hc : Elab (.tm G c a (Context.decode x) u)) (hd : Elab (.tm G d b (Context.decode y) v)) :
    Elab (.tm G (.two .app (.one .fst (RawSum.term a b)) c) (.two .sum a b)
      (Context.decode (HomotopyPushout.Binary.Universal.sum x y))
      (Russell.atArgument (Context.decode x) _ (leftArrow x y) u)) ∧
    Elab (.tm G (.two .app (.one .fst (.one .snd (RawSum.term a b))) d) (.two .sum a b)
      (Context.decode (HomotopyPushout.Binary.Universal.sum x y))
      (Russell.atArgument (Context.decode y) _ (rightArrow x y) v)) :=
  ⟨(ha.sumLeft hb).sumLeftFn.atArgument hc,(ha.sumRight hb).sumRightFn.atArgument hd⟩

theorem Elab.openSum :
    Elab (.ty G (.two .sum a b) (Context.decode (HomotopyPushout.Binary.Universal.sum x y)) Display.decode_bounded) ∧
    Elab (.tm G (.one .fst (RawSum.term a b)) (Expr.fn a (.two .sum a b))
      (lhs x y) (leftTerm x y)) ∧
    Elab (.tm G (.one .fst (.one .snd (RawSum.term a b))) (Expr.fn b (.two .sum a b))
      (rhs x y) (rightTerm x y)) :=
  ⟨(ha.sum hb).decode,ha.sumLeft hb,ha.sumRight hb⟩

end Context.Russell
end RSTT.Triangulated
