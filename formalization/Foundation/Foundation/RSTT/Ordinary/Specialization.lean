import Foundation.RSTT.Ordinary.Support

/-!
# A free type declaration over a mixed arity

Instantiate the last slot by any type formed at the arity over the old
language. The retraction is on expressions and judgments. It imposes no
identity between derivation trees.
-/
namespace RSTT.Ordinary
variable {S : Signature} {T : Language S} {D : Arity S} {n m : Nat}

namespace Replacement

def last (T : Language S) {n m} (A : Ty S n m) : Replacement S :=
  fun i p q =>
    if i = T.entries.length then
      if e : n = p then
        if f : m = q then f ▸ (e ▸ A : Ty S p m) else .symbol i Point.var Tm.var
      else .symbol i Point.var Tm.var
    else .symbol i Point.var Tm.var

theorem last_fixes (A : Ty S n m) : (last T A).Fixes T :=
  fun i hi p q => by simp only [last, ite_eq_right (Nat.ne_of_lt hi)]

theorem last_value (T : Language S) (A : Ty S n m) :
    last T A T.entries.length n m = A := by simp [last]

theorem specialize_symbol (T : Language S) {p q} (A : Ty S p q)
    (ρ : PSub S p n) (σ : TSub S n q m) :
    (Ty.symbol T.entries.length ρ σ).inst (last T A) =
      (A.ps ρ).sub (TSub.inst (last T A) σ) := by
  rw [Ty.inst, last_value]
  rfl

theorem specialize_generic (T : Language S) (A : Ty S n m) :
    (Ty.symbol T.entries.length Point.var Tm.var).inst (last T A) = A := by
  rw [specialize_symbol, Ty.ps_id]
  exact Ty.sub_id _

variable {A : Ty S D.n D.m}

def last_typed (v : T.Valid) (a : IsType (arityBase T D) D.tel A) :
    Typed (T.append [D]) T.entries (last T A) := by
  intro i R e
  change (T.entries ++ [D])[i]? = some R at e
  by_cases h : i < T.entries.length
  · rw [List.getElem?_append_left h] at e
    have ctx : R.tel.inst (last T A) = R.tel := (v.lookup e).fixed (last_fixes A)
    rw [ctx, last_fixes A i h]
    exact generic v e
  · rw [List.getElem?_append_right (Nat.le_of_not_gt h)] at e
    cases he : i - T.entries.length with
    | zero =>
      have ii : i = T.entries.length := by omega
      simp [he] at e
      subst R
      subst i
      have ctx : D.tel.inst (last T A) = D.tel := a.regular.ctx.fixed (last_fixes A)
      rw [ctx, last_value]
      exact a
    | succ j => simp [he] at e

/-- The variable and tope inputs are unchanged. The ordinary telescope,
terms, and J annotations are instantiated simultaneously. -/
def specialize (v : T.Valid) (a : IsType (arityBase T D) D.tel A)
    {B : Base (T.append [D]) n} {Γ : Ctx S n m} {z : Judgment S n m}
    (d : Derivation B Γ z) :
    Derivation (T := T) ⟨B.cube,B.faces⟩ (Γ.inst (last T A)) (z.inst (last T A)) :=
  Typed.map (last_typed v a) d

theorem retract (A : Ty S D.n D.m) {B : Base T n} {Γ : Ctx S n m}
    {z : Judgment S n m} (d : Derivation B Γ z) :
    Γ.inst (last T A) = Γ ∧ z.inst (last T A) = z :=
  ⟨d.regular.ctx.fixed (last_fixes A), d.fixed_judgment (last_fixes A)⟩

/-- In particular every derivation over the included old context can
be brought back at any judgment fixed by specialization. -/
def restrict (v : T.Valid) (a : IsType (arityBase T D) D.tel A)
    {B : Base T n} {Γ : Ctx S n m} {z : Judgment S n m}
    (w : WFContext B Γ) (fixed : z.inst (last T A) = z)
    (d : Derivation (B.append [D]) Γ z) : Derivation B Γ z := by
  have q := specialize v a d
  have c : Γ.inst (last T A) = Γ := w.fixed (last_fixes A)
  rw [c, fixed] at q
  exact q

end Replacement
end RSTT.Ordinary
