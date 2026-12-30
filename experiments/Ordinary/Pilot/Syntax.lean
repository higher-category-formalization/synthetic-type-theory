import Foundation.RSTT.Simplicial.Rules
import Foundation.RSTT.Tope.Consequence

/-!
Two independent scopes. A lambda binds one ordinary variable. The
codomains of Π and Σ have that same extended scope. Point substitution
does not change ordinary depth. Type annotations live on derivations.
-/
open RSTT RSTT.Simplicial
namespace Pilot

inductive Tm (n : Nat) : Nat → Type where
  | var (i : Fin m) : Tm n m
  | unit : Tm n m
  | refl (x : Tm n m) : Tm n m
  | abort : Tm n m
  | glue (p q : Tope sig n) (a b : Tm n m) : Tm n m
  | lam (b : Tm n (m+1)) : Tm n m
  | app (f a : Tm n m) : Tm n m
  | pair (a b : Tm n m) : Tm n m
  | fst (w : Tm n m) : Tm n m
  | snd (w : Tm n m) : Tm n m

inductive Ty (n : Nat) : Nat → Type where
  | unit : Ty n m
  | path (A : Ty n m) (a b : Tm n m) : Ty n m
  | pi (A : Ty n m) (P : Ty n (m+1)) : Ty n m
  | sigma (A : Ty n m) (P : Ty n (m+1)) : Ty n m

inductive Ctx (n : Nat) : Nat → Type where
  | nil : Ctx n 0
  | snoc : Ctx n m → Ty n m → Ctx n (m+1)

abbrev Sub (n m k : Nat) := Fin m → Tm n k
abbrev Points (n k : Nat) := PSub sig n k

variable {n m k l : Nat}

def up (r : Fin m → Fin k) : Fin (m+1) → Fin (k+1) :=
  Fin.cases 0 (fun i => (r i).succ)

def Tm.ren {m k : Nat} (r : Fin m → Fin k) : Tm n m → Tm n k
  | .var i => .var (r i)
  | .unit => .unit
  | .refl a => .refl (a.ren r)
  | .abort => .abort
  | .glue p q a b => .glue p q (a.ren r) (b.ren r)
  | .lam b => .lam (b.ren (up r))
  | .app f a => .app (f.ren r) (a.ren r)
  | .pair a b => .pair (a.ren r) (b.ren r)
  | .fst w => .fst (w.ren r)
  | .snd w => .snd (w.ren r)

def Tm.ps {m : Nat} (ρ : Points n k) : Tm n m → Tm k m
  | .var x => .var x
  | .unit => .unit
  | .refl a => .refl (a.ps ρ)
  | .abort => .abort
  | .glue p q a b => .glue (p.subst ρ) (q.subst ρ) (a.ps ρ) (b.ps ρ)
  | .lam b => .lam (b.ps ρ)
  | .app f a => .app (f.ps ρ) (a.ps ρ)
  | .pair a b => .pair (a.ps ρ) (b.ps ρ)
  | .fst w => .fst (w.ps ρ)
  | .snd w => .snd (w.ps ρ)

def Ty.ps {m : Nat} (ρ : Points n k) : Ty n m → Ty k m
  | .unit => .unit
  | .path A a b => .path (A.ps ρ) (a.ps ρ) (b.ps ρ)
  | .pi A P => .pi (A.ps ρ) (P.ps ρ)
  | .sigma A P => .sigma (A.ps ρ) (P.ps ρ)

def Ctx.ps (ρ : Points n k) {m : Nat} : Ctx n m → Ctx k m
  | .nil => .nil
  | .snoc Γ A => .snoc (Γ.ps ρ) (A.ps ρ)

namespace Sub
def shift : Sub n m (m+1) := fun x => .var x.succ
def one (a : Tm n m) : Sub n (m+1) m := Fin.cases a Tm.var
def lift (σ : Sub n m k) : Sub n (m+1) (k+1) :=
  Fin.cases (.var 0) (fun x => (σ x).ren Fin.succ)
def ps (ρ : Points n k) (σ : Sub n m l) : Sub k m l := fun x => (σ x).ps ρ
end Sub

def Tm.sub {m l : Nat} (σ : Sub n m l) : Tm n m → Tm n l
  | .var i => σ i
  | .unit => .unit
  | .refl x => .refl (x.sub σ)
  | .abort => .abort
  | .glue p q a b => .glue p q (a.sub σ) (b.sub σ)
  | .lam b => .lam (b.sub (Sub.lift σ))
  | .app f a => .app (f.sub σ) (a.sub σ)
  | .pair a b => .pair (a.sub σ) (b.sub σ)
  | .fst w => .fst (w.sub σ)
  | .snd w => .snd (w.sub σ)

def Ty.sub {m l : Nat} (σ : Sub n m l) : Ty n m → Ty n l
  | .unit => .unit
  | .path A a b => .path (A.sub σ) (a.sub σ) (b.sub σ)
  | .pi A P => .pi (A.sub σ) (P.sub (Sub.lift σ))
  | .sigma A P => .sigma (A.sub σ) (P.sub (Sub.lift σ))

def Sub.comp (σ : Sub n m k) (τ : Sub n k l) : Sub n m l := fun x => (σ x).sub τ

def Ctx.lookup {m : Nat} : Ctx n m → Fin m → Ty n m
  | .nil => Fin.elim0
  | .snoc Γ A => Fin.cases (A.sub Sub.shift) (fun i => (Γ.lookup i).sub Sub.shift)

@[simp] theorem Sub.lift_id : lift (Tm.var : Sub n m m) = Tm.var := by
  funext i
  cases i using Fin.cases <;> rfl

@[simp] theorem Tm.sub_id (x : Tm n m) : x.sub Tm.var = x := by
  induction x <;> simp [sub, *]

@[simp] theorem Ty.sub_id (A : Ty n m) : A.sub Tm.var = A := by
  induction A <;> simp [sub, *]

theorem Tm.ren_comp (t : Tm n m) (r : Fin m → Fin k) (s : Fin k → Fin l) :
    (t.ren r).ren s = t.ren (fun i => s (r i)) := by
  induction t generalizing k l <;> simp [ren, *]
  congr 2
  funext i
  cases i using Fin.cases <;> rfl

theorem Tm.sub_ren (t : Tm n m) (σ : Sub n m k) (r : Fin k → Fin l) :
    (t.sub σ).ren r = t.sub (fun i => (σ i).ren r) := by
  induction t generalizing k l <;> simp [sub, ren, *]
  congr 2
  funext i
  cases i using Fin.cases <;> simp [Sub.lift, up, ren, ren_comp]

theorem Tm.ren_sub (t : Tm n m) (r : Fin m → Fin k) (σ : Sub n k l) :
    (t.ren r).sub σ = t.sub (fun i => σ (r i)) := by
  induction t generalizing k l <;> simp [sub, ren, *]
  congr 2
  funext i
  cases i using Fin.cases <;> rfl

theorem Tm.shift_eq (t : Tm n m) : t.ren Fin.succ = t.sub Sub.shift := by
  have h := t.sub_ren Tm.var Fin.succ
  rw [sub_id] at h
  exact h

theorem Sub.lift_succ (σ : Sub n m k) (i : Fin m) :
    lift σ i.succ = (σ i).sub shift := (σ i).shift_eq

theorem Sub.lift_comp (σ : Sub n m k) (τ : Sub n k l) :
    comp (lift σ) (lift τ) = lift (comp σ τ) := by
  funext i
  cases i using Fin.cases <;> simp [lift, comp, Tm.sub, Tm.ren_sub, Tm.sub_ren]

theorem Tm.sub_comp (x : Tm n m) (σ : Sub n m k) (τ : Sub n k l) :
    (x.sub σ).sub τ = x.sub (Sub.comp σ τ) := by
  induction x generalizing k l <;> simp [sub, Sub.lift_comp, *]
  rfl

theorem Ty.sub_comp (A : Ty n m) (σ : Sub n m k) (τ : Sub n k l) :
    (A.sub σ).sub τ = A.sub (Sub.comp σ τ) := by
  induction A generalizing k l <;> simp [sub, Tm.sub_comp, Sub.lift_comp, *]

@[simp] theorem Tm.ps_id (a : Tm n m) : a.ps Point.var = a := by
  induction a <;> simp [ps, *]

@[simp] theorem Ty.ps_id (A : Ty n m) : A.ps Point.var = A := by
  induction A <;> simp [ps, *]

@[simp] theorem Ctx.ps_id (Γ : Ctx n m) : Γ.ps Point.var = Γ := by
  induction Γ <;> simp [ps, *]

theorem Tm.ps_comp (x : Tm n m) (ρ : Points n k) (τ : Points k l) :
    (x.ps ρ).ps τ = x.ps (PSub.comp ρ τ) := by
  induction x <;> simp [ps, Tope.subst_comp, *]

theorem Ty.ps_comp (A : Ty n m) (ρ : Points n k) (τ : Points k l) :
    (A.ps ρ).ps τ = A.ps (PSub.comp ρ τ) := by
  induction A <;> simp [ps, Tm.ps_comp, *]

theorem Ctx.ps_comp (Γ : Ctx n m) (ρ : Points n k) (τ : Points k l) :
    (Γ.ps ρ).ps τ = Γ.ps (PSub.comp ρ τ) := by
  induction Γ <;> simp [ps, Ty.ps_comp, *]

theorem Tm.ren_ps (x : Tm n m) (r : Fin m → Fin l) (ρ : Points n k) :
    (x.ren r).ps ρ = (x.ps ρ).ren r := by
  induction x generalizing l <;> simp [ren, ps, *]

theorem Sub.ps_lift (σ : Sub n m l) (ρ : Points n k) :
    ps ρ (lift σ) = lift (ps ρ σ) := by
  funext i
  cases i using Fin.cases <;> simp [lift, ps, Tm.ps, Tm.ren_ps]

theorem Tm.mixed (x : Tm n m) (σ : Sub n m l) (ρ : Points n k) :
    (x.sub σ).ps ρ = (x.ps ρ).sub (Sub.ps ρ σ) := by
  induction x generalizing l <;> simp [sub, ps, Sub.ps_lift, *]
  rfl

theorem Ty.mixed (A : Ty n m) (σ : Sub n m l) (ρ : Points n k) :
    (A.sub σ).ps ρ = (A.ps ρ).sub (Sub.ps ρ σ) := by
  induction A generalizing l <;> simp [sub, ps, Tm.mixed, Sub.ps_lift, *]

theorem Ctx.lookup_ps (Γ : Ctx n m) (ρ : Points n k) (i : Fin m) :
    (Γ.ps ρ).lookup i = (Γ.lookup i).ps ρ := by
  induction Γ with
  | nil => exact Fin.elim0 i
  | snoc Γ A h =>
    cases i using Fin.cases with
    | zero => exact (A.mixed Sub.shift ρ).symm
    | succ i =>
      change ((Γ.ps ρ).lookup i).sub Sub.shift = ((Γ.lookup i).sub Sub.shift).ps ρ
      rw [h, Ty.mixed]; rfl

theorem Sub.ps_one (a : Tm n m) (ρ : Points n k) :
    ps ρ (one a) = one (a.ps ρ) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem Sub.lift_one (σ : Sub n (m+1) l) :
    comp (lift (fun i : Fin m => σ i.succ)) (one (σ 0)) = σ := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change ((σ i.succ).ren Fin.succ).sub (one (σ 0)) = σ i.succ
    rw [Tm.ren_sub]
    exact (σ i.succ).sub_id

theorem Sub.shift_lift (σ : Sub n m k) :
    comp shift (lift σ) = comp σ shift :=
  funext (lift_succ σ)

theorem Sub.one_comp (a : Tm n m) (σ : Sub n m k) :
    comp (one a) σ = comp (lift σ) (one (a.sub σ)) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change σ i = ((σ i).ren Fin.succ).sub (one (a.sub σ))
    rw [Tm.ren_sub]
    exact (σ i).sub_id.symm

theorem Tm.inst_sub (b : Tm n (m+1)) (a : Tm n m) (σ : Sub n m k) :
    (b.sub (Sub.one a)).sub σ = (b.sub (Sub.lift σ)).sub (Sub.one (a.sub σ)) := by
  rw [sub_comp, sub_comp, Sub.one_comp]

theorem Ty.inst_sub (P : Ty n (m+1)) (a : Tm n m) (σ : Sub n m k) :
    (P.sub (Sub.one a)).sub σ = (P.sub (Sub.lift σ)).sub (Sub.one (a.sub σ)) := by
  rw [sub_comp, sub_comp, Sub.one_comp]

theorem Tm.shift_sub (f : Tm n m) (σ : Sub n m k) :
    (f.sub Sub.shift).sub (Sub.lift σ) = (f.sub σ).sub Sub.shift := by
  rw [sub_comp, sub_comp, Sub.shift_lift]

theorem Ty.reopen (P : Ty n (m+1)) :
    (P.sub (Sub.lift Sub.shift)).sub (Sub.one (.var 0)) = P := by
  have e : Sub.comp (Sub.lift (Sub.shift : Sub n m (m+1))) (Sub.one (.var 0)) = Tm.var := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [sub_comp, e, sub_id]

end Pilot
