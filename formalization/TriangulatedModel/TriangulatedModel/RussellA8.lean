import TriangulatedModel.Russell

/-!
# Tiny interval rules in the elaboration graph

Read the two types before boxing as split presentations of the
function types. The ordinary composite is elaborated as a whole.
The flat action then follows by the existing map rule.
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

open FlatParameters ModeAction
open TT (Expr)

variable {g : Env} {X : Cubes.{u+1}} {G : Scope.Frame g X}
    {a b : Expr} {v w : (universeType (shapeLock.obj X)).Value}
    (ha : Elab (.tm (g := g.lock .flat) (G.locked .flat) a (.univ 0)
      (universeType (shapeLock.obj X)) v))
    (hb : Elab (.tm (g := g.lock .flat) (G.locked .flat) b (.univ 0)
      (universeType (shapeLock.obj X)) w))

include ha hb

theorem Elab.tinyAction :
    Elab (.tm G (FlatParameters.action a b)
      (Expr.fn (FlatParameters.source a b) (FlatParameters.target a b))
      (arrow (A8.sourceBox v w) (A8.targetBox v w)) (A8.action v w)) :=
  (ha.tinyDomain hb).mapFlat (ha.tinyCodomain hb) (ha.tinyUnderlying hb)

theorem Elab.tinyProof :
    Elab (.tm G (.two .tiny a b) (FlatParameters.axiom8 a b)
      (A8.equivalence v w) (A8.witness v w)) ∧
    (A8.inducedAction v w).left ≫ (A8.targetBox v w).coord =
      ((A8.sourceBox v w).body _ (A8.action v w)).val ∧
    WeakEquivalence (A8.inducedAction v w).left ∧
    trivialFibrations _ (A8.equivalence v w).projection :=
  ⟨ha.tiny hb (ha.tinyAction hb),A8.induced_body v w,A8.equivalent v w,A8.contractible v w⟩

end Context.Russell
end RSTT.Triangulated
