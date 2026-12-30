import Foundation.RSTT.Ordinary.Derivation

/-!
# Simultaneous substitution for ordinary type symbols

A replacement has a body for every raw slot and pair of dimensions. Only
the body at a declared arity will be used on well-formed syntax. Variables
in a body are formal arguments, not free variables of the calling context.
-/
namespace RSTT.Ordinary
variable {S : Signature} {n m k l : Nat}

abbrev Replacement (S : Signature) := ∀ (_i p q : Nat), Ty S p q

variable (θ : Replacement S)

mutual
def Tm.inst (θ : Replacement S) {n m} : Tm S n m → Tm S n m
  | .var i => .var i
  | .unit => .unit
  | .j R d => .j (R.inst θ) (d.inst θ)
  | .refl a => .refl (a.inst θ)
  | .abort => .abort
  | .glue p q a b => .glue p q (a.inst θ) (b.inst θ)
  | .lam b => .lam (b.inst θ)
  | .app f a => .app (f.inst θ) (a.inst θ)
  | .pair a b => .pair (a.inst θ) (b.inst θ)
  | .fst w => .fst (w.inst θ)
  | .snd w => .snd (w.inst θ)
  | .extLam ψ b => .extLam ψ (b.inst θ)
  | .eval f s => .eval (f.inst θ) s

def Ty.inst (θ : Replacement S) {n m} : Ty S n m → Ty S n m
  | @Ty.symbol _ _ _ p q i ρ σ => ((θ i p q).ps ρ).sub (fun j => (σ j).inst θ)
  | .unit => .unit
  | .path A a b => .path (A.inst θ) (a.inst θ) (b.inst θ)
  | .pi A P => .pi (A.inst θ) (P.inst θ)
  | .sigma A P => .sigma (A.inst θ) (P.inst θ)
  | .ext φ ψ A a => .ext φ ψ (A.inst θ) (a.inst θ)
end

def TSub.inst (σ : TSub S n m k) : TSub S n m k := fun i => (σ i).inst θ

def Ctx.inst (θ : Replacement S) {m} : Ctx S n m → Ctx S n m
  | .nil => .nil
  | .snoc Γ A => .snoc (Γ.inst θ) (A.inst θ)

def Judgment.inst : Judgment S n m → Judgment S n m
  | .ctx => .ctx
  | .ty A => .ty (A.inst θ)
  | .tm a A => .tm (a.inst θ) (A.inst θ)
  | .te A C => .te (A.inst θ) (C.inst θ)
  | .eq a b A => .eq (a.inst θ) (b.inst θ) (A.inst θ)

mutual
theorem Tm.inst_ren {n m k : Nat} (x : Tm S n m) (r : Fin m → Fin k) :
    (x.ren r).inst θ = (x.inst θ).ren r :=
  match x with
  | .var .. | .unit | .j .. | .refl .. | .abort | .glue .. | .lam .. | .app ..
  | .pair .. | .fst .. | .snd .. | .extLam .. | .eval .. => by
    simp only [Tm.ren, Tm.inst, Tm.inst_ren, Ty.inst_ren]

theorem Ty.inst_ren {n m k : Nat} (x : Ty S n m) (r : Fin m → Fin k) :
    (x.ren r).inst θ = (x.inst θ).ren r :=
  match x with
  | .symbol .. | .unit | .path .. | .pi .. | .sigma .. | .ext .. => by
    simp only [Ty.ren, Ty.inst, Tm.inst_ren, Ty.inst_ren, Ty.sub_ren]
end

mutual
theorem Tm.inst_ps {n m k : Nat} (x : Tm S n m) (ρ : PSub S n k) :
    (x.ps ρ).inst θ = (x.inst θ).ps ρ :=
  match x with
  | .var .. | .unit | .j .. | .refl .. | .abort | .glue .. | .lam .. | .app ..
  | .pair .. | .fst .. | .snd .. | .extLam .. | .eval .. => by
    simp only [Tm.ps, Tm.inst, Tm.inst_ps, Ty.inst_ps]

theorem Ty.inst_ps {n m k : Nat} (x : Ty S n m) (ρ : PSub S n k) :
    (x.ps ρ).inst θ = (x.inst θ).ps ρ :=
  match x with
  | .symbol .. | .unit | .path .. | .pi .. | .sigma .. | .ext .. => by
    simp only [Ty.ps, Ty.inst, Tm.inst_ps, Ty.inst_ps, Ty.mixed, Ty.ps_comp] <;> rfl
end


theorem TSub.inst_lift (σ : TSub S n m k) :
    TSub.inst θ (TSub.lift σ) = TSub.lift (TSub.inst θ σ) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ i => exact Tm.inst_ren θ (σ i) Fin.succ

theorem TSub.inst_ps (σ : TSub S n m k) (ρ : PSub S n l) :
    TSub.inst θ (TSub.ps ρ σ) = TSub.ps ρ (TSub.inst θ σ) :=
  funext fun i => Tm.inst_ps θ (σ i) ρ

theorem TSub.inst_one (a : Tm S n m) :
    TSub.inst θ (TSub.one a) = TSub.one (a.inst θ) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem TSub.inst_shift : TSub.inst θ (TSub.shift : TSub S n m (m+1)) = TSub.shift := rfl

mutual
theorem Tm.replace_sub {n m k : Nat} (x : Tm S n m) (σ : TSub S n m k) :
    (x.sub σ).inst θ = (x.inst θ).sub (TSub.inst θ σ) :=
  match x with
  | .var .. | .unit | .j .. | .refl .. | .abort | .glue .. | .lam .. | .app ..
  | .pair .. | .fst .. | .snd .. | .extLam .. | .eval .. => by
    simp only [Tm.sub, Tm.inst, Tm.replace_sub, Ty.replace_sub, TSub.inst_ps, TSub.inst_lift] <;> rfl

theorem Ty.replace_sub {n m k : Nat} (x : Ty S n m) (σ : TSub S n m k) :
    (x.sub σ).inst θ = (x.inst θ).sub (TSub.inst θ σ) :=
  match x with
  | .symbol .. | .unit | .path .. | .pi .. | .sigma .. | .ext .. => by
    simp only [Ty.sub, Ty.inst, Tm.replace_sub, Ty.replace_sub, Ty.sub_comp, TSub.inst_ps, TSub.inst_lift] <;> rfl
end


theorem Ctx.inst_ps (Γ : Ctx S n m) (ρ : PSub S n k) :
    (Γ.ps ρ).inst θ = (Γ.inst θ).ps ρ := by
  induction Γ <;> simp only [Ctx.ps, Ctx.inst, Ty.inst_ps, *]

theorem Ctx.inst_lookup (Γ : Ctx S n m) (i : Fin m) :
    (Γ.lookup i).inst θ = (Γ.inst θ).lookup i := by
  induction Γ with
  | nil => exact Fin.elim0 i
  | snoc Γ A ih =>
    cases i using Fin.cases <;> simp only [Ctx.inst, Ctx.lookup, Fin.cases_zero,
      Fin.cases_succ, Ty.replace_sub, TSub.inst_shift, ih]

theorem Ty.inst_jType (A : Ty S n m) (a : Tm S n m) (C : Ty S n (m+2)) :
    (A.jType a C).inst θ = (A.inst θ).jType (a.inst θ) (C.inst θ) := by
  simp only [jType, inst, Ty.replace_sub, Tm.replace_sub, Tm.inst, TSub.inst_shift]

theorem Ty.inst_atPath (C : Ty S n (m+2)) (x p : Tm S n m) :
    (C.atPath x p).inst θ = (C.inst θ).atPath (x.inst θ) (p.inst θ) := by
  simp only [atPath, Ty.replace_sub, TSub.inst_lift, TSub.inst_one]

def Over.inst (θ : Replacement S) {Γ : Ctx S n m} {Θ : Ctx S n l} {σ : TSub S n m l} {k j}
    {X : Ctx S n k} {Y : Ctx S n j} {f : TSub S n k j} (o : Over Γ Θ σ X Y f) :
    Over (Γ.inst θ) (Θ.inst θ) (TSub.inst θ σ) (X.inst θ) (Y.inst θ) (TSub.inst θ f) :=
  match o with
  | .nil => .nil
  | .snoc d A => by
    simp only [Ctx.inst, Ty.replace_sub, TSub.inst_lift]
    exact .snoc (d.inst θ) _

end RSTT.Ordinary
