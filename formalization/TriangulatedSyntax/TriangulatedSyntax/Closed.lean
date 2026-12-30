import TriangulatedSyntax.Transpose
/-! Closedness follows from the derivation. No test of a hand-written
list of constants is needed. In particular the three projections of
the last axiom cannot be applied to an ordinary bound variable. -/
namespace RSTT.TT
open Form

namespace Expr

theorem weakenScope (x : Expr) {n m : Nat} (h : inScope n x) (e : n ≤ m) :
    inScope m x := by
  induction x generalizing n m <;> simp only [inScope, Bool.and_eq_true, decide_eq_true_eq] at *
  case var => exact Nat.lt_of_lt_of_le h e
  case bind i j => exact ⟨i h.1 e,j h.2 (Nat.succ_le_succ e)⟩
  case one i => exact i h e
  case two i j => exact ⟨i h.1 e,j h.2 e⟩
  case pack i j l => exact ⟨⟨i h.1.1 e,j h.1.2 e⟩,l h.2 e⟩
  all_goals rfl

theorem constant_wk {x : Expr} (h : inScope 0 x) (n : Nat) : wk n x = x :=
  closed_wk _ n (weakenScope x h (Nat.zero_le n))

theorem constant_sub {x : Expr} (h : inScope 0 x) (z : Expr) (n : Nat) : subst n z x = x :=
  closed_subst _ z n (weakenScope x h (Nat.zero_le n))

end Expr

theorem bound {g : Context} {n : Nat} {a : Expr} (h : lookup g n = some a) :
    n < g.length := by
  induction g generalizing n a with
  | nil => cases h
  | cons _ _ ih =>
    cases n with
    | zero => exact Nat.zero_lt_succ _
    | succ n =>
      simp only [lookup,Option.map_eq_some_iff] at h
      obtain ⟨_,e,_⟩ := h
      exact Nat.succ_lt_succ (ih e)

theorem Has.scope {g t a} (h : Has g t a) : Expr.inScope g.length t := by
  induction h <;> simp only [Expr.inScope,List.length_cons,List.length_nil,
    Bool.and_eq_true,decide_eq_true_eq] at *
  case var h => exact bound h
  case expand => assumption
  case pack => exact ⟨⟨by assumption,by assumption⟩,by assumption⟩
  case tiny i j => exact ⟨Expr.weakenScope _ i (Nat.zero_le _),Expr.weakenScope _ j (Nat.zero_le _)⟩
  all_goals first | assumption | rfl | exact ⟨by assumption,by assumption⟩ |
    exact Expr.weakenScope _ (by assumption) (Nat.zero_le _)

theorem no_unrestricted {g a} : ¬ Has g (.one .repr (.var 0)) a := by
  have aux {e t} (u : Has g e t) : e ≠ .one .repr (.var 0) := by
    induction u with
    | expand _ _ _ i => exact i
    | reprT h =>
      intro e
      cases e
      exact absurd h.scope (by decide)
    | _ => intro e; cases e
  exact fun h => aux h rfl
end RSTT.TT
