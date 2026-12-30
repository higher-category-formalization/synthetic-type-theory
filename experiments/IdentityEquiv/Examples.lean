import FlatParameters.Map

open RSTT RSTT.TT RSTT.FlatParameters

variable {Γ : Env} {a b : Expr} {i : Nat}
variable (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ i))
include ha hb in
example : Judges Γ (idToEquiv i a b) (Expr.fn (.two .ident a b) (equivType a b)) :=
  Canonical.typed ha hb

include ha hb in
example : Judges Γ (axiom1 i a b) (.univ (i+1)) := Canonical.axiomTyped ha hb

include ha hb in
example : Judges Γ (.two .ua a b) (axiom1 i a b) := Canonical.univalence ha hb

example : Conv (.one .fst (.two .app (idToEquiv i a a) (.one .refl a)))
    (Expr.bind .lam a (.var 0)) := Canonical.betaMap i a

example : Judges .empty (.two .ua (.univ 0) (.univ 0)) (axiom1 1 (.univ 0) (.univ 0)) :=
  Canonical.univalence (.typeU 0) (.typeU 0)
