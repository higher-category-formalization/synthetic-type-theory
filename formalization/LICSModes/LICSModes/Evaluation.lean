import LICSModes.Finite
import LICSModes.Structural

/-!
Compositional evaluation of raw terms. An environment assigns values
to all declarations, including those behind locks. Modal introduction
tags the value. Elimination opens this tag. This is the discrete
interpretation of each mode on finite sets.
-/
namespace RSTT.LICS.Finite
open Val
variable {m n : Nat}
abbrev Env (n : Nat) := Fin n → Val

def push (ρ : Env n) (x : Val) : Env (n+1) := Fin.cases x ρ

def eval : {n : Nat} → Expr n → Env n → Val
  | _, .var i, ρ => ρ i
  | _, .one, _ => enum [nil]
  | _, .star, _ => nil
  | _, .bit, _ => enum [bit true, bit false]
  | _, .lit b, _ => bit b
  | _, .cond _ x t u, ρ => if eval x ρ = bit true then eval t ρ else eval u ρ
  | _, .sigma A B, ρ => sigma (eval A ρ) (fun x => eval B (push ρ x))
  | _, .pair x y, ρ => pair (eval x ρ) (eval y ρ)
  | _, .fst p, ρ => first (eval p ρ)
  | _, .snd p, ρ => second (eval p ρ)
  | _, .path _ x y, ρ => path (eval x ρ) (eval y ρ)
  | _, .refl _, _ => nil
  | _, .ind _ d _ _, ρ => eval d ρ
  | _, .modPath μ _, _ => mark μ nil
  | _, .unmodPath _ _, _ => nil
  | _, .sect _ _, _ => nil
  | _, .retr _ _, _ => nil
  | _, .ap _ f x, ρ => (eval f ρ).lookup (eval x ρ)
  | _, .lam _ A t, ρ => table (fun x => eval t (push ρ x)) (eval A ρ).elts
  | _, .pi _ A B, ρ => pi (eval A ρ) (fun x => eval B (push ρ x))
  | _, .box μ A, ρ => modal μ (eval A ρ)
  | _, .intro μ t, ρ => mark μ (eval t ρ)
  | _, .letMod _ _ _ u v, ρ => eval v (push ρ (eval u ρ).unmark)

theorem push_up (ρ : Env n) (r : Ren m n) (x) :
    push ρ x ∘ up r = push (ρ ∘ r) x := by
  funext i; cases i using Fin.cases <;> rfl

theorem eval_ren (t : Expr m) (r : Ren m n) (ρ : Env n) :
    eval (t.ren r) ρ = eval t (ρ ∘ r) := by
  induction t generalizing n <;> simp_all [eval,Expr.ren,push_up]

def act (s : Subst m n) (ρ : Env n) : Env m := fun i => eval (s i) ρ

theorem act_lift (s : Subst m n) (ρ : Env n) (x) :
    act (lift s) (push ρ x) = push (act s ρ) x := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change eval ((s i).ren Fin.succ) (push ρ x) = eval (s i) ρ
    rw [eval_ren]; rfl

theorem eval_sub (t : Expr m) (s : Subst m n) (ρ : Env n) :
    eval (t.sub s) ρ = eval t (act s ρ) := by
  induction t generalizing n <;> simp_all [eval,Expr.sub,act_lift]
  rfl

theorem eval_single (t : Expr (n+1)) (x : Expr n) (ρ : Env n) :
    eval (t.sub (single x)) ρ = eval t (push ρ (eval x ρ)) := by
  rw [eval_sub]
  congr 1; funext i; cases i using Fin.cases <;> rfl

theorem eval_double (t : Expr (n+2)) (x p : Expr n) (ρ : Env n) :
    eval (t.sub (double x p)) ρ = eval t (push (push ρ (eval x ρ)) (eval p ρ)) := by
  rw [eval_sub]
  congr 1; funext i; cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

theorem eval_branch (t : Expr (n+1)) (μ : Mode) (ρ : Env n) (x : Val) :
    eval (t.sub (branch μ)) (push ρ x) = eval t (push ρ (mark μ x)) := by
  rw [eval_sub]
  congr 1; funext i; cases i using Fin.cases <;> rfl

theorem eval_weak (t : Expr n) (ρ : Env n) (x : Val) :
    eval (t.ren Fin.succ) (push ρ x) = eval t ρ := by
  rw [eval_ren]; rfl

def Fits (Γ : Ctx n) (ρ : Env n) : Prop :=
  ∀ i, ρ i ∈ (eval (Γ.type i) ρ).elts

variable {Γ : Ctx n} {ρ : Env n}
theorem Fits.lock (h : Fits Γ ρ) (μ : Mode) : Fits (Γ.lock μ) ρ := h
theorem Fits.extend (h : Fits Γ ρ) {A x} (μ : Mode) (hx : x ∈ (eval A ρ).elts) :
    Fits (Γ.snoc μ A) (push ρ x) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    change x ∈ (eval (A.ren Fin.succ) (push ρ x)).elts
    rwa [eval_weak]
  | succ i =>
    change ρ i ∈ (eval ((Γ.type i).ren Fin.succ) (push ρ x)).elts
    rw [eval_weak]
    exact h i

def Holds (ρ : Env n) : Judg n → Prop
  | .ty A => enum (eval A ρ).elts = eval A ρ
  | .tm t A => eval t ρ ∈ (eval A ρ).elts
  | .teq A B => eval A ρ = eval B ρ
  | .eq t u _ => eval t ρ = eval u ρ

end RSTT.LICS.Finite
