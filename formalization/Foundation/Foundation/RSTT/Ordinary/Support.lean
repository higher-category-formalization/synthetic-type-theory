import Foundation.RSTT.Ordinary.Transport

/-!
# Finite support and elimination of the last declaration

It suffices for a replacement to fix the slots of the source. In particular
there is no assumption about raw syntax at future slots.
-/
namespace RSTT.Ordinary
variable {S : Signature} {T : Language S} {n m k l : Nat} {θ : Replacement S}

def Replacement.Fixes (θ : Replacement S) (T : Language S) : Prop :=
  ∀ i, i < T.entries.length → ∀ p q, θ i p q = .symbol i Point.var Tm.var

theorem Over.fixes {Γ : Ctx S n m} {Θ : Ctx S n l} {σ : TSub S n m l} {k j}
    {X : Ctx S n k} {Y : Ctx S n j} {f : TSub S n k j}
    (o : Over Γ Θ σ X Y f) (h : TSub.inst θ σ = σ) : TSub.inst θ f = f := by
  induction o with
  | nil => exact h
  | snoc _ _ ih => rw [TSub.inst_lift, ih]

def Fixed (θ : Replacement S) (Γ : Ctx S n m) : Judgment S n m → Prop
  | .ctx => Γ.inst θ = Γ
  | .ty A => A.inst θ = A
  | .tm a A => a.inst θ = a ∧ A.inst θ = A
  | .te A C => A.inst θ = A ∧ C.inst θ = C
  | .eq a b A => a.inst θ = a ∧ b.inst θ = b ∧ A.inst θ = A

set_option maxHeartbeats 3000000 in
theorem Derivation.fixed {B : Base T n} {Γ : Ctx S n m} {z : Judgment S n m}
    (d : Derivation B Γ z) (h : θ.Fixes T) : Fixed θ Γ z := by
  induction d
  case symbolF e w p v _ ih =>
    have lt := List.getElem?_eq_some_iff.mp e
    simp only [Fixed, Ty.inst, h _ lt.1, Ty.ps, Ty.sub, Tm.ps, Tm.sub]
    congr 1
    funext j
    exact (ih j).1
  case symbolEq _ _ _ _ _ l r _ => exact ⟨l, r⟩
  case star a tail u ha hu =>
    have f := tail.fixes (θ := θ) (by rw [TSub.inst_one, ha.1])
    simp only [Fixed, Ty.replace_sub, Tm.replace_sub, f, hu.1, hu.2.1, hu.2.2, and_self]
  all_goals
    simp_all only [Fixed, Ctx.inst_lookup, Ctx.inst, Ty.inst_ps, Tm.inst_ps, Ty.replace_sub,
      Tm.replace_sub, TSub.inst_one, TSub.inst_shift, TSub.inst_lift, Ty.jType, Ty.atPath,
      Ty.inst, Tm.inst, Ty.pi.injEq, Ty.sigma.injEq, Ty.path.injEq, Ty.ext.injEq,
      true_and, and_true, and_self]

theorem Derivation.fixed_judgment {B : Base T n} {Γ : Ctx S n m} {z : Judgment S n m}
    (d : Derivation B Γ z) (h : θ.Fixes T) : z.inst θ = z := by
  have p := d.fixed h
  cases z <;> simp only [Fixed] at p <;> simp [Judgment.inst, *]

end RSTT.Ordinary
