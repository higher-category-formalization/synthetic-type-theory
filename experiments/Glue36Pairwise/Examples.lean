import FlatParameters.Glue36Pairwise

/-! A test on paired lines suffices over both base universes. -/
namespace RSTT.FlatParameters.Derivation.Glue36.Client
open TT TT.Form Open
open Promotion.DiagramTest (P)

example (Γ : Env) (n : Nat) (hn : n ≤ 1) {h : Expr}
    (mark : Judges (context Γ n) h (pairwise x a w 3)) :
    ∃ d, Judges (context Γ n) d
      (GlueLift.markMap I P base a (bundle x a w) (glue x a w) 3) := by
  have v : Judges (context Γ n) (pairwiseOp n) ((pairwise x a w 3).fn (full 3)) :=
    pairwiseTyped Γ n (by omega)
  exact ⟨_, v.applyFn mark⟩

end RSTT.FlatParameters.Derivation.Glue36.Client
