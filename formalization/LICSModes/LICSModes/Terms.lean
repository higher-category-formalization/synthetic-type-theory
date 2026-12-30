import LICSModes.Mode

/-!
Intrinsically scoped expressions. The de Bruijn operations extend
Multimodal.Terms to two-binder motives and the full modal signature.
The argument order of letMod is outer lock ν, inner modality μ.
-/
namespace RSTT.LICS
open Mode
inductive Expr : Nat → Type where
  | var : Fin n → Expr n
  | one : Expr n
  | star : Expr n
  | bit : Expr n
  | lit : Bool → Expr n
  | cond : Expr (n+1) → Expr n → Expr n → Expr n → Expr n
  | sigma : Expr n → Expr (n+1) → Expr n
  | pair : Expr n → Expr n → Expr n
  | fst : Expr n → Expr n
  | snd : Expr n → Expr n
  | path : Expr n → Expr n → Expr n → Expr n
  | refl : Expr n → Expr n
  | ind : Expr (n+2) → Expr n → Expr n → Expr n → Expr n
  | modPath : Mode → Expr n → Expr n
  | unmodPath : Mode → Expr n → Expr n
  | sect : Mode → Expr n → Expr n
  | retr : Mode → Expr n → Expr n
  | ap : Mode → Expr n → Expr n → Expr n
  | lam : Mode → Expr n → Expr (n+1) → Expr n
  | pi : Mode → Expr n → Expr (n+1) → Expr n
  | box : Mode → Expr n → Expr n
  | intro : Mode → Expr n → Expr n
  | letMod : Mode → Mode → Expr (n+1) → Expr n → Expr (n+1) → Expr n

abbrev Ren (m n : Nat) := Fin m → Fin n
abbrev Subst (m n : Nat) := Fin m → Expr n

def up (f : Ren m n) : Ren (m+1) (n+1) := Fin.cases 0 fun i => (f i).succ
@[simp] theorem up_zero (f : Ren m n) : up f 0 = 0 := rfl
@[simp] theorem up_succ (f : Ren m n) (i) : up f i.succ = (f i).succ := rfl

def Expr.ren (r : Ren m n) : Expr m → Expr n
  | .var i => .var (r i)
  | .one => .one
  | .star => .star
  | .bit => .bit
  | .lit b => .lit b
  | .cond B x t u => .cond (B.ren (up r)) (x.ren r) (t.ren r) (u.ren r)
  | .sigma A B => .sigma (A.ren r) (B.ren (up r))
  | .pair a b => .pair (a.ren r) (b.ren r)
  | .fst p => .fst (p.ren r)
  | .snd p => .snd (p.ren r)
  | .path A x y => .path (A.ren r) (x.ren r) (y.ren r)
  | .refl x => .refl (x.ren r)
  | .ind B d y p => .ind (B.ren (up (up r))) (d.ren r) (y.ren r) (p.ren r)
  | .modPath μ p => .modPath μ (p.ren r)
  | .unmodPath μ p => .unmodPath μ (p.ren r)
  | .sect μ p => .sect μ (p.ren r)
  | .retr μ p => .retr μ (p.ren r)
  | .ap μ f x => .ap μ (f.ren r) (x.ren r)
  | .lam μ A v => .lam μ (A.ren r) (v.ren (up r))
  | .pi μ A B => .pi μ (A.ren r) (B.ren (up r))
  | .box μ A => .box μ (A.ren r)
  | .intro μ x => .intro μ (x.ren r)
  | .letMod μ ν B u v => .letMod μ ν (B.ren (up r)) (u.ren r) (v.ren (up r))

def lift (s : Subst m n) : Subst (m+1) (n+1) :=
  Fin.cases (.var 0) fun i => (s i).ren Fin.succ
@[simp] theorem lift_zero (s : Subst m n) : lift s 0 = .var 0 := rfl
@[simp] theorem lift_succ (s : Subst m n) (i) : lift s i.succ = (s i).ren Fin.succ := rfl

def Expr.sub (s : Subst m n) : Expr m → Expr n
  | .var i => s i
  | .one => .one
  | .star => .star
  | .bit => .bit
  | .lit b => .lit b
  | .cond B x t u => .cond (B.sub (lift s)) (x.sub s) (t.sub s) (u.sub s)
  | .sigma A B => .sigma (A.sub s) (B.sub (lift s))
  | .pair a b => .pair (a.sub s) (b.sub s)
  | .fst p => .fst (p.sub s)
  | .snd p => .snd (p.sub s)
  | .path A x y => .path (A.sub s) (x.sub s) (y.sub s)
  | .refl x => .refl (x.sub s)
  | .ind B d y p => .ind (B.sub (lift (lift s))) (d.sub s) (y.sub s) (p.sub s)
  | .modPath μ p => .modPath μ (p.sub s)
  | .unmodPath μ p => .unmodPath μ (p.sub s)
  | .sect μ p => .sect μ (p.sub s)
  | .retr μ p => .retr μ (p.sub s)
  | .ap μ f x => .ap μ (f.sub s) (x.sub s)
  | .lam μ A v => .lam μ (A.sub s) (v.sub (lift s))
  | .pi μ A B => .pi μ (A.sub s) (B.sub (lift s))
  | .box μ A => .box μ (A.sub s)
  | .intro μ x => .intro μ (x.sub s)
  | .letMod μ ν B u v => .letMod μ ν (B.sub (lift s)) (u.sub s) (v.sub (lift s))

variable {l m n : Nat}

theorem up_comp (r : Ren l m) (s : Ren m n) : up s ∘ up r = up (s ∘ r) := by
  funext i; cases i using Fin.cases <;> rfl

theorem Expr.ren_ren (t : Expr l) (r : Ren l m) (s : Ren m n) :
    (t.ren r).ren s = t.ren (s ∘ r) := by
  induction t generalizing m n <;> simp_all [ren,up_comp]

theorem lift_pre (r : Ren l m) (s : Subst m n) : lift s ∘ up r = lift (s ∘ r) := by
  funext i; cases i using Fin.cases <;> rfl

theorem Expr.ren_sub (t : Expr l) (r : Ren l m) (s : Subst m n) :
    (t.ren r).sub s = t.sub (s ∘ r) := by
  induction t generalizing m n <;> simp_all [sub,ren,lift_pre]

theorem lift_post (s : Subst l m) (r : Ren m n) :
    (fun i => (lift s i).ren (up r)) = lift (fun i => (s i).ren r) := by
  funext i; cases i using Fin.cases
  · rfl
  · simp only [lift_succ,Expr.ren_ren]; rfl

theorem Expr.sub_ren (t : Expr l) (s : Subst l m) (r : Ren m n) :
    (t.sub s).ren r = t.sub (fun i => (s i).ren r) := by
  induction t generalizing m n <;> simp_all [sub,ren,lift_post]

theorem lift_comp (s : Subst l m) (r : Subst m n) :
    (fun i => (lift s i).sub (lift r)) = lift (fun i => (s i).sub r) := by
  funext i; cases i using Fin.cases
  · rfl
  · simp only [lift_succ,Expr.ren_sub,Expr.sub_ren]; rfl

theorem Expr.sub_sub (t : Expr l) (s : Subst l m) (r : Subst m n) :
    (t.sub s).sub r = t.sub (fun i => (s i).sub r) := by
  induction t generalizing m n <;> simp_all [sub,lift_comp]

theorem lift_id : lift (@Expr.var m) = Expr.var := by
  funext i; cases i using Fin.cases <;> rfl

@[simp] theorem Expr.sub_id (t : Expr m) : t.sub Expr.var = t := by
  induction t <;> simp_all [sub,lift_id]

def single (x : Expr n) : Subst (n+1) n := Fin.cases x Expr.var

theorem Expr.sub_single (v : Expr (m+1)) (x : Expr m) (s : Subst m n) :
    (v.sub (single x)).sub s = (v.sub (lift s)).sub (single (x.sub s)) := by
  rw [sub_sub, sub_sub]
  congr 1
  funext i
  cases i using Fin.cases
  · rfl
  · rw [lift_succ,ren_sub]
    exact (sub_id _).symm

@[simp] theorem Expr.ren_id (x : Expr n) : x.ren id = x := by
  have hu {k : Nat} : up (@id (Fin k)) = id := by funext j; cases j using Fin.cases <;> rfl
  induction x <;> simp_all only [Expr.ren,id_eq]

def branch (ν : Mode) : Subst (n+1) (n+1) :=
  Fin.cases (.intro ν (.var 0)) (fun i => .var i.succ)

theorem motive_beta (ν : Mode) (B : Expr (n+1)) (x : Expr n) :
    (B.sub (branch ν)).sub (single x) = B.sub (single (.intro ν x)) := by
  rw [Expr.sub_sub]; congr 1; funext i; cases i using Fin.cases <;> rfl

theorem motive_sub (ν : Mode) (B : Expr (m+1)) (s : Subst m n) :
    (B.sub (branch ν)).sub (lift s) = (B.sub (lift s)).sub (branch ν) := by
  rw [Expr.sub_sub, Expr.sub_sub]; congr 1; funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    rw [lift_succ,Expr.ren_sub]
    show (s i).ren Fin.succ = (s i).sub (Expr.var ∘ Fin.succ)
    exact (Expr.sub_id _).symm.trans (Expr.ren_sub (s i) Fin.succ Expr.var)


theorem Expr.var_ren (v : Expr m) (r : Ren m n) :
    v.sub (Expr.var ∘ r) = v.ren r := by
  rw [← Expr.ren_sub, Expr.sub_id]

theorem Expr.ren_single (v : Expr (m+1)) (x : Expr m) (r : Ren m n) :
    (v.sub (single x)).ren r = (v.ren (up r)).sub (single (x.ren r)) := by
  rw [sub_ren,ren_sub]
  congr 1
  funext i; cases i using Fin.cases <;> rfl

theorem motive_ren (μ : Mode) (B : Expr (m+1)) (r : Ren m n) :
    (B.sub (branch μ)).ren (up r) = (B.ren (up r)).sub (branch μ) := by
  rw [Expr.sub_ren, Expr.ren_sub]; congr 1
  funext i; cases i using Fin.cases <;> rfl

def double (x p : Expr n) : Subst (n+2) n := Fin.cases p (single x)

theorem Expr.ren_double (B : Expr (m+2)) (x p : Expr m) (r : Ren m n) :
    (B.sub (double x p)).ren r =
      (B.ren (up (up r))).sub (double (x.ren r) (p.ren r)) := by
  rw [sub_ren,ren_sub]
  congr 1
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

theorem Expr.sub_double (B : Expr (m+2)) (x p : Expr m) (s : Subst m n) :
    (B.sub (double x p)).sub s =
      (B.sub (lift (lift s))).sub (double (x.sub s) (p.sub s)) := by
  rw [sub_sub,sub_sub]
  congr 1
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      rw [lift_succ,lift_succ,ren_sub,ren_sub]
      exact (sub_id _).symm

end RSTT.LICS
