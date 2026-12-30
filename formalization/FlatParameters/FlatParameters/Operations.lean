import TriangulatedSyntax
import LICSModes.Contexts

/-! Simultaneous operations on the original trees. Bindings are at
index zero. The operations agree with TT's one-variable operations. -/
namespace RSTT.FlatParameters
open TT LICS.Mode
abbrev Mode := LICS.Mode

abbrev Ren := Nat → Nat
abbrev Sub := Nat → Expr

def up (r : Ren) : Ren
  | 0 => 0
  | i+1 => r i + 1

def lift (s : Sub) : Sub
  | 0 => .var 0
  | i+1 => (s i).wk 0

def rename (r : Ren) : Expr → Expr
  | .var i => .var (r i)
  | .bind o a t => .bind o (rename r a) (rename (up r) t)
  | .one o t => .one o (rename r t)
  | .two o t u => .two o (rename r t) (rename r u)
  | .pack a t u => .pack (rename r a) (rename r t) (rename r u)
  | t => t

def sub (s : Sub) : Expr → Expr
  | .var i => s i
  | .bind o a t => .bind o (sub s a) (sub (lift s) t)
  | .one o t => .one o (sub s t)
  | .two o t u => .two o (sub s t) (sub s u)
  | .pack a t u => .pack (sub s a) (sub s t) (sub s u)
  | t => t

def insertAt (k : Nat) (i : Nat) := if i < k then i else i+1

theorem rename_insert (t : Expr) (k : Nat) : rename (insertAt k) t = t.wk k := by
  have h (j : Nat) : up (insertAt j) = insertAt (j+1) := by
    funext i
    cases i <;> simp [insertAt, up] <;> split <;> rfl
  induction t generalizing k <;> simp_all only [rename, Expr.wk] <;> rfl

theorem rename_succ (t : Expr) : rename Nat.succ t = t.wk 0 := by
  have e : insertAt 0 = Nat.succ := by funext i; simp [insertAt]
  rw [← e, rename_insert]

def replaceAt (k : Nat) (x : Expr) (i : Nat) :=
  if i == k then x else Expr.var (if i < k then i else i-1)

theorem sub_replace (t x : Expr) (k : Nat) : sub (replaceAt k x) t = Expr.subst k x t := by
  have h (j : Nat) (y : Expr) : lift (replaceAt j y) = replaceAt (j+1) (y.wk 0) := by
    funext i
    cases i with
    | zero => simp [lift, replaceAt]
    | succ i =>
      by_cases l : i < j
      · simp [lift, replaceAt, Expr.wk, l, Nat.ne_of_lt l]
      by_cases e : i = j
      · subst i; simp [lift, replaceAt]
      simp [lift, replaceAt, Expr.wk, l, e, Nat.sub_add_cancel (show 1 ≤ i by omega)]
  induction t generalizing k x <;> simp_all only [sub, Expr.subst] <;> rfl

@[simp] theorem rename_id (t : Expr) : rename id t = t := by
  have h : up id = id := by funext i; cases i <;> rfl
  induction t <;> simp_all only [rename] <;> rfl

@[simp] theorem sub_id (t : Expr) : sub .var t = t := by
  have h : lift .var = Expr.var := by
    funext i
    cases i <;> simp [lift, Expr.wk]
  induction t <;> simp_all only [sub] <;> rfl

theorem ren_ren (r s : Ren) (t : Expr) :
    rename s (rename r t) = rename (s ∘ r) t := by
  have h (r s : Ren) : up s ∘ up r = up (s ∘ r) := by funext i; cases i <;> rfl
  induction t generalizing r s <;> simp_all only [rename] <;> rfl

theorem ren_sub (r : Ren) (s : Sub) (t : Expr) :
    sub s (rename r t) = sub (s ∘ r) t := by
  have h (r : Ren) (s : Sub) : lift s ∘ up r = lift (s ∘ r) := by funext i; cases i <;> rfl
  induction t generalizing r s <;> simp_all only [rename, sub] <;> rfl

theorem ren_wk (r : Ren) (t : Expr) :
    rename (up r) (t.wk 0) = (rename r t).wk 0 := by
  rw [← rename_succ, ← rename_succ, ren_ren, ren_ren]
  rfl

theorem sub_ren (s : Sub) (r : Ren) (t : Expr) :
    rename r (sub s t) = sub (rename r ∘ s) t := by
  have h (s : Sub) (r : Ren) : rename (up r) ∘ lift s = lift (rename r ∘ s) := by
    funext i
    cases i with
    | zero => rfl
    | succ => exact ren_wk _ _
  induction t generalizing r s <;> simp_all only [rename, sub] <;> rfl

theorem sub_wk (s : Sub) (t : Expr) :
    sub (lift s) (t.wk 0) = (sub s t).wk 0 := by
  rw [← rename_succ, ← rename_succ, ren_sub, sub_ren]
  exact congrArg (fun z => sub z t) (funext fun i => (rename_succ (s i)).symm)

theorem sub_sub (r s : Sub) (t : Expr) :
    sub s (sub r t) = sub (sub s ∘ r) t := by
  have h (r s : Sub) : sub (lift s) ∘ lift r = lift (sub s ∘ r) := by
    funext i
    cases i with
    | zero => rfl
    | succ => exact sub_wk _ _
  induction t generalizing r s <;> simp_all only [sub] <;> rfl

theorem ren_inst (r : Ren) (t y : Expr) : rename r (Expr.subst 0 y t) =
    Expr.subst 0 (rename r y) (rename (up r) t) := by
  rw [← sub_replace, ← sub_replace, sub_ren, ren_sub]
  apply congrArg (fun z => sub z t)
  funext i
  cases i <;> simp [replaceAt, up, rename]

theorem sub_inst (s : Sub) (t y : Expr) : sub s (Expr.subst 0 y t) =
    Expr.subst 0 (sub s y) (sub (lift s) t) := by
  rw [← sub_replace, ← sub_replace, sub_sub, sub_sub]
  apply congrArg (fun z => sub z t)
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change sub s (.var i) = sub _ ((s i).wk 0)
    rw [sub_replace, Expr.sub_wk]; rfl

theorem ren_fn (r : Ren) (a b : Expr) : rename r (a.fn b) = (rename r a).fn (rename r b) := by
  simp only [Expr.fn, rename, ren_wk]

theorem sub_fn (s : Sub) (a b : Expr) : sub s (a.fn b) = (sub s a).fn (sub s b) := by
  simp only [Expr.fn, sub, sub_wk]

theorem wk_fn (a b : Expr) : (a.fn b).wk 0 = (a.wk 0).fn (b.wk 0) := by
  rw [← rename_succ, ren_fn, rename_succ, rename_succ]

theorem basic_ren (c : Basic) (r : Ren) : rename r (basicType c 0) = basicType c 0 := by
  cases c <;> rfl

theorem basic_sub (c : Basic) (s : Sub) : sub s (basicType c 0) = basicType c 0 := by
  cases c <;> rfl

end RSTT.FlatParameters
