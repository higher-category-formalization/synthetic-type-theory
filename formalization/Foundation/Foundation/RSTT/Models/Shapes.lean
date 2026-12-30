import Foundation.RSTT.Models.Valuation
import Foundation.RSTT.Shape.Basic

/-!
# Membership and shape inclusions

A shape denotes a predicate on values of its ambient cube. The value
used to refute an inclusion need not be denoted by a closed point.
-/

namespace RSTT.Interpretation

variable {S : Signature} {I J : Cube S} {T : Theory S}

def Contains (M : Interpretation S) (A : Shape I) (x : Val M.Carrier) : Prop :=
  M.Sorted I x ∧ M.test (fun _ => x) A.pred

variable {M : Interpretation S} {A B : Shape I} {x : Val M.Carrier}

/-- Testing a shape at a well-typed point computes semantic membership. -/
theorem Assigns.atPoint {n : Nat} {Ξ : CubeCtx S n} {ρ : M.Env n} {s : Point S n}
    (a : M.Assigns Ξ ρ) (hs : Typed Ξ s I) (A : Shape I) :
    M.test ρ (A.atPoint s) ↔ M.Contains A (M.eval ρ s) := by
  rw [Shape.atPoint, test_subst]
  exact ⟨fun h => ⟨a.typed hs, h⟩, fun h => h.2⟩

theorem contains_product {C : Shape J} {y : Val M.Carrier} :
    M.Contains (A.product C) (.pair x y) ↔ M.Contains A x ∧ M.Contains C y := by
  unfold Contains Shape.product Shape.inter Shape.preimage Shape.atPoint
  simp only [test, test_subst]
  exact ⟨fun h => ⟨⟨h.1.projections.1, h.2.1⟩, ⟨h.1.projections.2, h.2.2⟩⟩,
    fun h => ⟨.pair h.1.1 h.2.1, h.1.2, h.2.2⟩⟩

/-- A derivable inclusion preserves membership in every model of the laws. -/
theorem Models.inclusion (ok : M.Models T) (d : Shape.Inclusion T A B)
    (h : M.Contains A x) : M.Contains B x := by
  refine ⟨h.1, ok.sound d.proof (fun _ => h.1) ?_⟩
  intro p hp
  cases List.mem_singleton.mp hp
  exact h.2

theorem Models.same (ok : M.Models T) (d : Shape.Same T A B) :
    M.Contains A x ↔ M.Contains B x :=
  ⟨ok.inclusion d.forward, ok.inclusion d.backward⟩

theorem Models.not_inclusion (ok : M.Models T) (ha : M.Contains A x) (hb : ¬ M.Contains B x) :
    ¬ Nonempty (Shape.Inclusion T A B) :=
  fun ⟨d⟩ => hb (ok.inclusion d ha)

end RSTT.Interpretation
