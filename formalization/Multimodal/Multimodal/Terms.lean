/-!
An intrinsically scoped raw calculus for the thinning of the mode theory to
the identity and an idempotent comonad. Availability and typing are separate.
Both types and terms are expressions. In `letMod μ ν B u v` the motive binds
a variable with annotation μ and the branch binds one with annotation μ ⋆ ν.
-/
namespace RSTT.Modal
inductive Tag where
  | plain
  | flat
  deriving DecidableEq, Repr

namespace Tag
def mul : Tag → Tag → Tag
  | plain, a => a
  | flat, _ => flat

scoped infixl:70 " ⋆ " => Tag.mul

def Cell : Tag → Tag → Prop
  | plain, flat => False
  | _, _ => True

instance (a b : Tag) : Decidable (Cell a b) := by cases a <;> cases b <;> simp [Cell] <;> infer_instance

@[simp] theorem right (μ : Tag) : μ ⋆ plain = μ := by cases μ <;> rfl
@[simp] theorem idem (μ : Tag) : μ ⋆ μ = μ := by cases μ <;> rfl
theorem assoc (μ ν ξ : Tag) : (μ ⋆ ν) ⋆ ξ = μ ⋆ (ν ⋆ ξ) := by cases μ <;> rfl
theorem refl (μ : Tag) : Cell μ μ := by cases μ <;> trivial
theorem trans {a b c : Tag} : Cell a b → Cell b c → Cell a c := by
  cases a <;> cases b <;> cases c <;> simp [Cell]
theorem horiz {a b c d : Tag} : Cell a b → Cell c d → Cell (a ⋆ c) (b ⋆ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [Cell,mul]
end Tag
open Tag

inductive Expr : Nat → Type where
  | var : Fin n → Expr n
  | atom : Nat → Expr n
  | ap : Tag → Expr n → Expr n → Expr n
  | lam : Tag → Expr n → Expr (n+1) → Expr n
  | pi : Tag → Expr n → Expr (n+1) → Expr n
  | box : Tag → Expr n → Expr n
  | intro : Tag → Expr n → Expr n
  | letMod : Tag → Tag → Expr (n+1) → Expr n → Expr (n+1) → Expr n

abbrev Ren (m n : Nat) := Fin m → Fin n
abbrev Subst (m n : Nat) := Fin m → Expr n

def up (f : Ren m n) : Ren (m+1) (n+1) := Fin.cases 0 fun i => (f i).succ
@[simp] theorem up_zero (f : Ren m n) : up f 0 = 0 := rfl
@[simp] theorem up_succ (f : Ren m n) (i) : up f i.succ = (f i).succ := rfl

def Expr.ren (r : Ren m n) : Expr m → Expr n
  | .var i => .var (r i)
  | .atom a => .atom a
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
  | .atom a => .atom a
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

end RSTT.Modal
