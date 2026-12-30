import Foundation.RSTT.Tope.Consequence
import Foundation.RSTT.Shape.Basic

/-!
Two independent scopes. Π, Σ and ordinary λ extend the term scope.
Extension types and extension λ extend the point scope. A shape is a
predicate on a singleton cube. Its inclusion evidence lives in the
derivation, so changing that evidence leaves terms and types unchanged.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Theory S}

mutual
inductive Tm (S : Signature) : Nat → Nat → Type where
  | var (i : Fin m) : Tm S n m
  | unit : Tm S n m
  | j (result : Ty S n m) (base : Tm S n m) : Tm S n m
  | refl (x : Tm S n m) : Tm S n m
  | abort : Tm S n m
  | glue (p q : Tope S n) (a b : Tm S n m) : Tm S n m
  | lam (b : Tm S n (m+1)) : Tm S n m
  | app (f a : Tm S n m) : Tm S n m
  | pair (a b : Tm S n m) : Tm S n m
  | fst (w : Tm S n m) : Tm S n m
  | snd (w : Tm S n m) : Tm S n m

  | extLam {I : Cube S} (ψ : Shape I) (b : Tm S (n+1) m) : Tm S n m
  | eval (f : Tm S n m) (s : Point S n) : Tm S n m

inductive Ty (S : Signature) : Nat → Nat → Type where
  | unit : Ty S n m
  /-- An absolute slot in the ordinary signature. The arity is checked at formation. -/
  | symbol {p q : Nat} (slot : Nat) (points : PSub S p n)
      (terms : Fin q → Tm S n m) : Ty S n m
  | path (A : Ty S n m) (a b : Tm S n m) : Ty S n m
  | pi (A : Ty S n m) (P : Ty S n (m+1)) : Ty S n m
  | sigma (A : Ty S n m) (P : Ty S n (m+1)) : Ty S n m

  | ext {I : Cube S} (φ ψ : Shape I) (A : Ty S (n+1) m) (a : Tm S (n+1) m) : Ty S n m
end

inductive Ctx (S : Signature) (n : Nat) : Nat → Type where
  | nil : Ctx S n 0
  | snoc : Ctx S n m → Ty S n m → Ctx S n (m+1)

abbrev TSub (S : Signature) (n m k : Nat) := Fin m → Tm S n k

variable {n m k l : Nat}

def up (r : Fin m → Fin k) : Fin (m+1) → Fin (k+1) :=
  Fin.cases 0 (fun i => (r i).succ)

mutual
def Tm.ren {n m k : Nat} (r : Fin m → Fin k) : Tm S n m → Tm S n k
  | .var i => .var (r i)
  | .unit => .unit
  | .j R d => .j (R.ren r) (d.ren r)
  | .refl a => .refl (a.ren r)
  | .abort => .abort
  | .glue p q a b => .glue p q (a.ren r) (b.ren r)
  | .lam b => .lam (b.ren (up r))
  | .app f a => .app (f.ren r) (a.ren r)
  | .pair a b => .pair (a.ren r) (b.ren r)
  | .fst w => .fst (w.ren r)
  | .snd w => .snd (w.ren r)
  | .extLam ψ b => .extLam ψ (b.ren r)
  | .eval f s => .eval (f.ren r) s

def Ty.ren {n m k : Nat} (r : Fin m → Fin k) : Ty S n m → Ty S n k
  | .symbol j u v => .symbol j (u) (fun i => (v i).ren r)
  | .unit => .unit
  | .path A a b => .path (A.ren r) (a.ren r) (b.ren r)
  | .pi A P => .pi (A.ren r) (P.ren (up r))
  | .sigma A P => .sigma (A.ren r) (P.ren (up r))
  | .ext φ ψ A a => .ext φ ψ (A.ren r) (a.ren r)
end

mutual
def Tm.ps {n m k : Nat} (ρ : PSub S n k) : Tm S n m → Tm S k m
  | .var x => .var x
  | .unit => .unit
  | .j R d => .j (R.ps ρ) (d.ps ρ)
  | .refl a => .refl (a.ps ρ)
  | .abort => .abort
  | .glue p q a b => .glue (p.subst ρ) (q.subst ρ) (a.ps ρ) (b.ps ρ)
  | .lam b => .lam (b.ps ρ)
  | .app f a => .app (f.ps ρ) (a.ps ρ)
  | .pair a b => .pair (a.ps ρ) (b.ps ρ)
  | .fst w => .fst (w.ps ρ)
  | .snd w => .snd (w.ps ρ)
  | .extLam ψ b => .extLam ψ (b.ps (.lift ρ))
  | .eval f s => .eval (f.ps ρ) (s.subst ρ)

def Ty.ps {n m k : Nat} (ρ : PSub S n k) : Ty S n m → Ty S k m
  | .symbol j u v => .symbol j (PSub.comp u ρ) (fun i => (v i).ps ρ)
  | .unit => .unit
  | .path A a b => .path (A.ps ρ) (a.ps ρ) (b.ps ρ)
  | .pi A P => .pi (A.ps ρ) (P.ps ρ)
  | .sigma A P => .sigma (A.ps ρ) (P.ps ρ)
  | .ext φ ψ A a => .ext φ ψ (A.ps (.lift ρ)) (a.ps (.lift ρ))
end

def Ctx.ps (ρ : PSub S n k) {m : Nat} : Ctx S n m → Ctx S k m
  | .nil => .nil
  | .snoc Γ A => .snoc (Γ.ps ρ) (A.ps ρ)

namespace TSub
def shift : TSub S n m (m+1) := fun x => .var x.succ
def one (a : Tm S n m) : TSub S n (m+1) m := Fin.cases a Tm.var
def lift (σ : TSub S n m k) : TSub S n (m+1) (k+1) :=
  Fin.cases (.var 0) (fun x => (σ x).ren Fin.succ)
def ps (ρ : PSub S n k) (σ : TSub S n m l) : TSub S k m l := fun x => (σ x).ps ρ
end TSub

mutual
def Tm.sub {n m l : Nat} (σ : TSub S n m l) : Tm S n m → Tm S n l
  | .var i => σ i
  | .unit => .unit
  | .j R d => .j (R.sub σ) (d.sub σ)
  | .refl x => .refl (x.sub σ)
  | .abort => .abort
  | .glue p q a b => .glue p q (a.sub σ) (b.sub σ)
  | .lam b => .lam (b.sub (TSub.lift σ))
  | .app f a => .app (f.sub σ) (a.sub σ)
  | .pair a b => .pair (a.sub σ) (b.sub σ)
  | .fst w => .fst (w.sub σ)
  | .snd w => .snd (w.sub σ)
  | .extLam ψ b => .extLam ψ (b.sub (TSub.ps .weaken σ))
  | .eval f s => .eval (f.sub σ) s

def Ty.sub {n m l : Nat} (σ : TSub S n m l) : Ty S n m → Ty S n l
  | .symbol j u v => .symbol j (u) (fun i => (v i).sub σ)
  | .unit => .unit
  | .path A a b => .path (A.sub σ) (a.sub σ) (b.sub σ)
  | .pi A P => .pi (A.sub σ) (P.sub (TSub.lift σ))
  | .sigma A P => .sigma (A.sub σ) (P.sub (TSub.lift σ))
  | .ext φ ψ A a => .ext φ ψ (A.sub (TSub.ps .weaken σ)) (a.sub (TSub.ps .weaken σ))
end

def TSub.comp (σ : TSub S n m k) (τ : TSub S n k l) : TSub S n m l := fun x => (σ x).sub τ

def Ctx.lookup {m : Nat} : Ctx S n m → Fin m → Ty S n m
  | .nil => Fin.elim0
  | .snoc Γ A => Fin.cases (A.sub TSub.shift) (fun i => (Γ.lookup i).sub TSub.shift)

@[simp] theorem TSub.lift_id : lift (Tm.var : TSub S n m m) = Tm.var := by
  funext i
  cases i using Fin.cases <;> rfl

@[simp] theorem TSub.ps_var (ρ : PSub S n k) : ps ρ (Tm.var : TSub S n m m) = Tm.var := rfl

mutual
theorem Tm.sub_id {n m : Nat} (x : Tm S n m) : x.sub Tm.var = x :=
  match x with
  | .var .. | .unit | .j .. | .refl .. | .abort | .glue .. | .lam .. | .app ..
  | .pair .. | .fst .. | .snd .. | .extLam .. | .eval .. => by
    simp only [Tm.sub, TSub.lift_id, TSub.ps_var, Tm.sub_id, Ty.sub_id]

theorem Ty.sub_id {n m : Nat} (x : Ty S n m) : x.sub Tm.var = x :=
  match x with
  | .symbol .. | .unit | .path .. | .pi .. | .sigma .. | .ext .. => by
    simp only [Ty.sub, TSub.lift_id, TSub.ps_var, Tm.sub_id, Ty.sub_id]
end
attribute [simp] Tm.sub_id Ty.sub_id

private theorem up_comp (r : Fin m → Fin k) (s : Fin k → Fin l) :
    (fun i => up s (up r i)) = up (fun i => s (r i)) := by
  funext i
  cases i using Fin.cases <;> rfl

mutual
theorem Tm.ren_comp {n m k l : Nat} (x : Tm S n m) (r : Fin m → Fin k) (s : Fin k → Fin l) :
    (x.ren r).ren s = x.ren (fun i => s (r i)) :=
  match x with
  | .var .. | .unit | .j .. | .refl .. | .abort | .glue .. | .lam .. | .app ..
  | .pair .. | .fst .. | .snd .. | .extLam .. | .eval .. => by
    simp only [Tm.ren, up_comp, Tm.ren_comp, Ty.ren_comp]

theorem Ty.ren_comp {n m k l : Nat} (x : Ty S n m) (r : Fin m → Fin k) (s : Fin k → Fin l) :
    (x.ren r).ren s = x.ren (fun i => s (r i)) :=
  match x with
  | .symbol .. | .unit | .path .. | .pi .. | .sigma .. | .ext .. => by
    simp only [Ty.ren, up_comp, Tm.ren_comp, Ty.ren_comp]
end

mutual
theorem Tm.ps_id {n m : Nat} (x : Tm S n m) : x.ps Point.var = x :=
  match x with
  | .var .. | .unit | .j .. | .refl .. | .abort | .glue .. | .lam .. | .app ..
  | .pair .. | .fst .. | .snd .. | .extLam .. | .eval .. => by
    simp only [Tm.ps, Tope.subst_id, Point.subst_id, PSub.lift_id, Tm.ps_id, Ty.ps_id]

theorem Ty.ps_id {n m : Nat} (x : Ty S n m) : x.ps Point.var = x :=
  match x with
  | .symbol .. | .unit | .path .. | .pi .. | .sigma .. | .ext .. => by
    simp only [Ty.ps, PSub.comp_id, PSub.lift_id, Tm.ps_id, Ty.ps_id]
end
attribute [simp] Tm.ps_id Ty.ps_id

@[simp] theorem Ctx.ps_id (Γ : Ctx S n m) : Γ.ps Point.var = Γ := by
  induction Γ <;> simp [ps, *]

mutual
theorem Tm.ps_comp {n m k l : Nat} (x : Tm S n m) (ρ : PSub S n k) (τ : PSub S k l) :
    (x.ps ρ).ps τ = x.ps (PSub.comp ρ τ) :=
  match x with
  | .var .. | .unit | .j .. | .refl .. | .abort | .glue .. | .lam .. | .app ..
  | .pair .. | .fst .. | .snd .. | .extLam .. | .eval .. => by
    simp only [Tm.ps, Tope.subst_comp, Point.subst_comp, PSub.lift_comp, Tm.ps_comp, Ty.ps_comp]

theorem Ty.ps_comp {n m k l : Nat} (x : Ty S n m) (ρ : PSub S n k) (τ : PSub S k l) :
    (x.ps ρ).ps τ = x.ps (PSub.comp ρ τ) :=
  match x with
  | .symbol .. | .unit | .path .. | .pi .. | .sigma .. | .ext .. => by
    simp only [Ty.ps, PSub.comp_assoc, PSub.lift_comp, Tm.ps_comp, Ty.ps_comp]
end

theorem Ctx.ps_comp (Γ : Ctx S n m) (ρ : PSub S n k) (τ : PSub S k l) :
    (Γ.ps ρ).ps τ = Γ.ps (PSub.comp ρ τ) := by
  induction Γ <;> simp [ps, Ty.ps_comp, *]

mutual
theorem Tm.ren_ps {n m k l : Nat} (x : Tm S n m) (r : Fin m → Fin l) (ρ : PSub S n k) :
    (x.ren r).ps ρ = (x.ps ρ).ren r :=
  match x with
  | .var .. | .unit | .j .. | .refl .. | .abort | .glue .. | .lam .. | .app ..
  | .pair .. | .fst .. | .snd .. | .extLam .. | .eval .. => by
    simp only [Tm.ren, Tm.ps, Tm.ren_ps, Ty.ren_ps]

theorem Ty.ren_ps {n m k l : Nat} (x : Ty S n m) (r : Fin m → Fin l) (ρ : PSub S n k) :
    (x.ren r).ps ρ = (x.ps ρ).ren r :=
  match x with
  | .symbol .. | .unit | .path .. | .pi .. | .sigma .. | .ext .. => by
    simp only [Ty.ren, Ty.ps, Tm.ren_ps, Ty.ren_ps]
end

theorem TSub.ps_lift (σ : TSub S n m l) (ρ : PSub S n k) :
    ps ρ (lift σ) = lift (ps ρ σ) := by
  funext i
  cases i using Fin.cases <;> simp [lift, ps, Tm.ps, Tm.ren_ps]

private theorem TSub.lift_ren (σ : TSub S n m k) (r : Fin k → Fin l) :
    (fun i => (lift σ i).ren (up r)) = lift (fun i => (σ i).ren r) := by
  funext i
  cases i using Fin.cases <;> simp [lift, up, Tm.ren, Tm.ren_comp]

private theorem TSub.ps_ren (σ : TSub S n m k) (r : Fin k → Fin l) :
    (fun i => (ps .weaken σ i).ren r) = ps .weaken (fun i => (σ i).ren r) :=
  funext fun i => ((σ i).ren_ps r .weaken).symm

mutual
theorem Tm.sub_ren {n m k l : Nat} (x : Tm S n m) (σ : TSub S n m k) (r : Fin k → Fin l) :
    (x.sub σ).ren r = x.sub (fun i => (σ i).ren r) :=
  match x with
  | .var .. | .unit | .j .. | .refl .. | .abort | .glue .. | .lam .. | .app ..
  | .pair .. | .fst .. | .snd .. | .extLam .. | .eval .. => by
    simp only [Tm.sub, Tm.ren, TSub.lift_ren, TSub.ps_ren, Tm.sub_ren, Ty.sub_ren]

theorem Ty.sub_ren {n m k l : Nat} (x : Ty S n m) (σ : TSub S n m k) (r : Fin k → Fin l) :
    (x.sub σ).ren r = x.sub (fun i => (σ i).ren r) :=
  match x with
  | .symbol .. | .unit | .path .. | .pi .. | .sigma .. | .ext .. => by
    simp only [Ty.sub, Ty.ren, TSub.lift_ren, TSub.ps_ren, Tm.sub_ren, Ty.sub_ren]
end

private theorem TSub.ren_lift (r : Fin m → Fin k) (σ : TSub S n k l) :
    (fun i => lift σ (up r i)) = lift (fun i => σ (r i)) := by
  funext i
  cases i using Fin.cases <;> rfl

mutual
theorem Tm.ren_sub {n m k l : Nat} (x : Tm S n m) (r : Fin m → Fin k) (σ : TSub S n k l) :
    (x.ren r).sub σ = x.sub (fun i => σ (r i)) :=
  match x with
  | .var .. | .unit | .j .. | .refl .. | .abort | .glue .. | .lam .. | .app ..
  | .pair .. | .fst .. | .snd .. | .extLam .. | .eval .. => by
    simp only [Tm.sub, Tm.ren, TSub.ren_lift, Tm.ren_sub, Ty.ren_sub] <;> rfl

theorem Ty.ren_sub {n m k l : Nat} (x : Ty S n m) (r : Fin m → Fin k) (σ : TSub S n k l) :
    (x.ren r).sub σ = x.sub (fun i => σ (r i)) :=
  match x with
  | .symbol .. | .unit | .path .. | .pi .. | .sigma .. | .ext .. => by
    simp only [Ty.sub, Ty.ren, TSub.ren_lift, Tm.ren_sub, Ty.ren_sub] <;> rfl
end

theorem Tm.shift_eq (t : Tm S n m) : t.ren Fin.succ = t.sub TSub.shift := by
  have h := t.sub_ren Tm.var Fin.succ
  rw [sub_id] at h
  exact h

theorem TSub.lift_succ (σ : TSub S n m k) (i : Fin m) :
    lift σ i.succ = (σ i).sub shift := (σ i).shift_eq

theorem TSub.lift_comp (σ : TSub S n m k) (τ : TSub S n k l) :
    comp (lift σ) (lift τ) = lift (comp σ τ) := by
  funext i
  cases i using Fin.cases <;> simp [lift, comp, Tm.sub, Tm.ren_sub, Tm.sub_ren]

theorem TSub.ps_ps (σ : TSub S n m l) (ρ : PSub S n k) {j} (τ : PSub S k j) :
    ps τ (ps ρ σ) = ps (PSub.comp ρ τ) σ :=
  funext fun i => (σ i).ps_comp ρ τ

mutual
theorem Tm.mixed {n m k l : Nat} (x : Tm S n m) (σ : TSub S n m l) (ρ : PSub S n k) :
    (x.sub σ).ps ρ = (x.ps ρ).sub (TSub.ps ρ σ) :=
  match x with
  | .var .. | .unit | .j .. | .refl .. | .abort | .glue .. | .lam .. | .app ..
  | .pair .. | .fst .. | .snd .. | .extLam .. | .eval .. => by
    simp only [Tm.sub, Tm.ps, TSub.ps_lift, TSub.ps_ps, PSub.weaken_lift, Tm.mixed, Ty.mixed] <;> rfl

theorem Ty.mixed {n m k l : Nat} (x : Ty S n m) (σ : TSub S n m l) (ρ : PSub S n k) :
    (x.sub σ).ps ρ = (x.ps ρ).sub (TSub.ps ρ σ) :=
  match x with
  | .symbol .. | .unit | .path .. | .pi .. | .sigma .. | .ext .. => by
    simp only [Ty.sub, Ty.ps, TSub.ps_lift, TSub.ps_ps, PSub.weaken_lift, Tm.mixed, Ty.mixed] <;> rfl
end

theorem TSub.ps_comp (σ : TSub S n m k) (τ : TSub S n k l) {j} (ρ : PSub S n j) :
    ps ρ (comp σ τ) = comp (ps ρ σ) (ps ρ τ) :=
  funext fun i => (σ i).mixed τ ρ

mutual
theorem Tm.sub_comp {n m k l : Nat} (x : Tm S n m) (σ : TSub S n m k) (τ : TSub S n k l) :
    (x.sub σ).sub τ = x.sub (TSub.comp σ τ) :=
  match x with
  | .var .. | .unit | .j .. | .refl .. | .abort | .glue .. | .lam .. | .app ..
  | .pair .. | .fst .. | .snd .. | .extLam .. | .eval .. => by
    simp only [Tm.sub, TSub.lift_comp, TSub.ps_comp, Tm.sub_comp, Ty.sub_comp] <;> rfl

theorem Ty.sub_comp {n m k l : Nat} (x : Ty S n m) (σ : TSub S n m k) (τ : TSub S n k l) :
    (x.sub σ).sub τ = x.sub (TSub.comp σ τ) :=
  match x with
  | .symbol .. | .unit | .path .. | .pi .. | .sigma .. | .ext .. => by
    simp only [Ty.sub, TSub.lift_comp, TSub.ps_comp, Tm.sub_comp, Ty.sub_comp] <;> rfl
end

theorem Ctx.lookup_ps (Γ : Ctx S n m) (ρ : PSub S n k) (i : Fin m) :
    (Γ.ps ρ).lookup i = (Γ.lookup i).ps ρ := by
  induction Γ with
  | nil => exact Fin.elim0 i
  | snoc Γ A h =>
    cases i using Fin.cases with
    | zero => exact (A.mixed TSub.shift ρ).symm
    | succ i =>
      change ((Γ.ps ρ).lookup i).sub TSub.shift = ((Γ.lookup i).sub TSub.shift).ps ρ
      rw [h, Ty.mixed]; rfl

theorem TSub.ps_one (a : Tm S n m) (ρ : PSub S n k) :
    ps ρ (one a) = one (a.ps ρ) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem TSub.lift_one (σ : TSub S n (m+1) l) :
    comp (lift (fun i : Fin m => σ i.succ)) (one (σ 0)) = σ := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change ((σ i.succ).ren Fin.succ).sub (one (σ 0)) = σ i.succ
    rw [Tm.ren_sub]
    exact (σ i.succ).sub_id

theorem TSub.shift_lift (σ : TSub S n m k) :
    comp shift (lift σ) = comp σ shift :=
  funext (lift_succ σ)

theorem TSub.one_comp (a : Tm S n m) (σ : TSub S n m k) :
    comp (one a) σ = comp (lift σ) (one (a.sub σ)) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change σ i = ((σ i).ren Fin.succ).sub (one (a.sub σ))
    rw [Tm.ren_sub]
    exact (σ i).sub_id.symm

theorem Tm.inst_sub (b : Tm S n (m+1)) (a : Tm S n m) (σ : TSub S n m k) :
    (b.sub (TSub.one a)).sub σ = (b.sub (TSub.lift σ)).sub (TSub.one (a.sub σ)) := by
  rw [sub_comp, sub_comp, TSub.one_comp]

theorem Ty.inst_sub (P : Ty S n (m+1)) (a : Tm S n m) (σ : TSub S n m k) :
    (P.sub (TSub.one a)).sub σ = (P.sub (TSub.lift σ)).sub (TSub.one (a.sub σ)) := by
  rw [sub_comp, sub_comp, TSub.one_comp]

theorem Tm.shift_sub (f : Tm S n m) (σ : TSub S n m k) :
    (f.sub TSub.shift).sub (TSub.lift σ) = (f.sub σ).sub TSub.shift := by
  rw [sub_comp, sub_comp, TSub.shift_lift]

theorem Ty.reopen (P : Ty S n (m+1)) :
    (P.sub (TSub.lift TSub.shift)).sub (TSub.one (.var 0)) = P := by
  have e : TSub.comp (TSub.lift (TSub.shift : TSub S n m (m+1))) (TSub.one (.var 0)) = Tm.var := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [sub_comp, e, sub_id]

/- Interaction of the point binder with weakening and instantiation. -/
theorem Ctx.weak_lift (Γ : Ctx S n m) (ρ : PSub S n k) :
    (Γ.ps .weaken).ps (.lift ρ) = (Γ.ps ρ).ps .weaken := by
  rw [ps_comp, ps_comp, PSub.weaken_lift]

theorem Tm.weak_lift (a : Tm S n m) (ρ : PSub S n k) :
    (a.ps .weaken).ps (.lift ρ) = (a.ps ρ).ps .weaken := by
  rw [ps_comp, ps_comp, PSub.weaken_lift]

theorem Ty.point_ps (A : Ty S (n+1) m) (s : Point S n) (ρ : PSub S n k) :
    (A.ps (.single s)).ps ρ = (A.ps (.lift ρ)).ps (.single (s.subst ρ)) := by
  rw [ps_comp, ps_comp, PSub.lift_single]

theorem Tm.point_ps (a : Tm S (n+1) m) (s : Point S n) (ρ : PSub S n k) :
    (a.ps (.single s)).ps ρ = (a.ps (.lift ρ)).ps (.single (s.subst ρ)) := by
  rw [ps_comp, ps_comp, PSub.lift_single]

@[simp] theorem TSub.ps_id (σ : TSub S n m k) : ps Point.var σ = σ :=
  funext fun i => (σ i).ps_id

theorem Tm.point_sub (a : Tm S (n+1) m) (s : Point S n) (σ : TSub S n m l) :
    (a.ps (.single s)).sub σ = (a.sub (TSub.ps .weaken σ)).ps (.single s) := by
  rw [mixed, TSub.ps_ps, PSub.weaken_single, TSub.ps_id]

theorem Ty.point_sub (A : Ty S (n+1) m) (s : Point S n) (σ : TSub S n m l) :
    (A.ps (.single s)).sub σ = (A.sub (TSub.ps .weaken σ)).ps (.single s) := by
  rw [mixed, TSub.ps_ps, PSub.weaken_single, TSub.ps_id]

/-- Telescope of based path induction, packaged as a curried result type.
The newest variable in C is the path, the next is its endpoint. -/
def Ty.jType (A : Ty S n m) (a : Tm S n m) (C : Ty S n (m+2)) : Ty S n m :=
  .pi A (.pi (.path (A.sub TSub.shift) (a.sub TSub.shift) (.var 0)) C)

def Ty.atPath (C : Ty S n (m+2)) (b q : Tm S n m) : Ty S n m :=
  (C.sub (TSub.lift (TSub.one b))).sub (TSub.one q)

theorem Ty.jType_sub (A : Ty S n m) (a : Tm S n m) (C : Ty S n (m+2)) (σ : TSub S n m k) :
    (A.jType a C).sub σ = (A.sub σ).jType (a.sub σ) (C.sub (TSub.lift (TSub.lift σ))) := by
  simp only [jType, sub, Tm.sub, Ty.sub_comp, TSub.shift_lift, Tm.shift_sub]
  rfl

theorem Ty.jType_ps (A : Ty S n m) (a : Tm S n m) (C : Ty S n (m+2)) (ρ : PSub S n k) :
    (A.jType a C).ps ρ = (A.ps ρ).jType (a.ps ρ) (C.ps ρ) := by
  simp only [jType, ps, Ty.mixed, Tm.mixed, Tm.ps]
  rfl

theorem Ty.atPath_sub (C : Ty S n (m+2)) (b q : Tm S n m) (σ : TSub S n m k) :
    (C.atPath b q).sub σ =
      (C.sub (TSub.lift (TSub.lift σ))).atPath (b.sub σ) (q.sub σ) := by
  rw [atPath, atPath, Ty.inst_sub, Ty.sub_comp _ _ (TSub.lift σ),
    Ty.sub_comp _ (TSub.lift (TSub.lift σ)), TSub.lift_comp, TSub.lift_comp, TSub.one_comp]

theorem Ty.atPath_ps (C : Ty S n (m+2)) (b q : Tm S n m) (ρ : PSub S n k) :
    (C.atPath b q).ps ρ = (C.ps ρ).atPath (b.ps ρ) (q.ps ρ) := by
  simp only [atPath, Ty.mixed, TSub.ps_one, TSub.ps_lift]

end RSTT.Ordinary

namespace RSTT

/-- The mixed arity of an ordinary type symbol. -/
structure Arity (S : Signature) where
  n : Nat
  m : Nat
  cube : CubeCtx S n
  faces : TopeCtx S n
  tel : Ordinary.Ctx S n m

/-- The tope axioms do not change when declaring ordinary type families.
Well-foundedness of the table is a separate judgment on prefixes. -/
structure Language (S : Signature) where
  topes : Theory S
  entries : List (Arity S)

variable {S : Signature}

def Theory.bare (T : Theory S) : Language S := ⟨T, []⟩

instance : Coe (Theory S) (Language S) := ⟨Theory.bare⟩
instance : Coe (Language S) (Theory S) := ⟨Language.topes⟩

end RSTT
