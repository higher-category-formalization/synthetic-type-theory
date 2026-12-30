import TriangulatedModel.BasedStability
import TriangulatedModel.Renaming

/-!
# Comparison with ordinary comprehension

The trivial lock and its transpose give the original paths and
substitutions. Under two ordinary binders the interpreted context
has the type expected by the based induction rule.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
open RSTT.LICS RSTT.LICS.Mode
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
attribute [local instance] kanQuillenModelCategory

namespace Scope
variable {m n : Nat} {Γ : Ctx n} {X : Cubes.{u}}

theorem plain_total (A : Family X) : Locked.total .plain A = A.total := rfl

theorem plain_newest (A : Family X) : Locked.newest .plain A = A.var := rfl

theorem plain_graph (A : Family X) (t : A.Value) : Locked.graph .plain A t = A.graph t := rfl

theorem plain_lock (G : Scope Γ X) : G.locked .plain = G := by
  have h : ∀ i ρ (e : Γ.use i ρ), (G.locked .plain).lookup i ρ e = G.lookup i ρ e := by
    intro i ρ e
    change (G.lookup i ρ e).pull ((ModeAction.compLock .plain ρ).hom.app X) = _
    rw [ModeAction.lock_plain_left]
    exact Element.pull_id _
  cases G
  unfold locked
  congr 1
  funext i ρ e
  exact h i ρ e

abbrev paths (G : Scope Γ X) (a x : Expr n) (A : Family X) (t : A.Value) :
    Scope (Γ.paths a x) (A.dependent t).total :=
  (G.snoc .plain a A).snoc .plain (Ctx.second a x) (A.dependent t)

end Scope
end RSTT.Triangulated.Context
