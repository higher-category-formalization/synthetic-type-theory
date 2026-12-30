import FlatParameters.FlatPath

/-! LICS §2.1 identifies a modal product up to equivalence with a
product over a modal type followed by elimination into the codomain.
Implement this latter presentation for ♭, including its computation law. -/
namespace RSTT.FlatParameters.FlatPi
open TT LICS.Mode
variable {Γ : Env} {a b t z x f : Expr} {i j : Nat}

def body (b : Expr) := Expr.bind .letFlat (.var 0) (rename (up Nat.succ) b)
def pi (a b : Expr) := Expr.bind .pi (.one .flat a) (body b)
def lam (a t : Expr) := Expr.bind .lam (.one .flat a) (body t)
def app (f x : Expr) := Expr.two .app f (.one .introFlat x)

theorem inst (b z : Expr) : Expr.subst 0 z (body b) = .bind .letFlat z b := by
  have e : lift (replaceAt 0 z) ∘ up Nat.succ = Expr.var := by
    funext k
    cases k <;> simp [Function.comp_apply, lift, up, replaceAt, Expr.wk]
  rw [body, ← sub_replace, sub, ren_sub, e, sub_id]
  rfl

theorem onBranch (b : Expr) : branch (body b) =
    .bind .letFlat (.one .introFlat (.var 0)) (rename (up Nat.succ) b) := by
  have e : lift boxTop ∘ up Nat.succ = Expr.var ∘ up Nat.succ := by
    funext k; cases k <;> rfl
  rw [branch, body, sub, ren_sub, e, ← ren_sub, sub_id]
  rfl

theorem branchBeta (b : Expr) : Conv (branch (body b)) b := by
  rw [onBranch]
  apply Conv.trans .letFlat
  have e : replaceAt 0 (.var 0) ∘ up Nat.succ = Expr.var := by
    funext k; cases k <;> simp [Function.comp_apply, up, replaceAt]
  rw [← sub_replace, ren_sub, e, sub_id]
  exact .refl _

theorem sub_body (s : Sub) (b : Expr) : sub (lift s) (body b) = body (sub (lift s) b) := by
  have e : lift (lift s) ∘ up Nat.succ = rename (up Nat.succ) ∘ lift s := by
    funext k
    cases k with
    | zero => rfl
    | succ k => simp only [Function.comp_apply,up,lift,ren_wk,rename_succ]
  rw [body, sub, ren_sub, e, ← sub_ren]
  rfl

theorem sub_pi (s : Sub) (a b : Expr) :
    sub s (pi a b) = pi (sub s a) (sub (lift s) b) := by
  simp only [pi, sub, sub_body]

theorem sub_lam (s : Sub) (a t : Expr) :
    sub s (lam a t) = lam (sub s a) (sub (lift s) t) := by
  simp only [lam, sub, sub_body]

theorem beta (a t x : Expr) : Conv (app (lam a t) x) (Expr.subst 0 x t) := by
  apply Conv.trans .beta
  rw [inst]
  exact .letFlat

theorem insert (ht : Judges (Γ.snoc flat a) t b) (w : Expr) (μ : Mode := plain) :
    Judges ((Γ.snoc μ w).snoc flat (a.wk 0)) (rename (up Nat.succ) t) (rename (up Nat.succ) b) := by
  have e : RenOK Γ (Γ.snoc μ w) Nat.succ := RenOK.weak
  have k := ht.ren (e.under (μ:=flat))
  rw [rename_succ] at k
  exact k

section
variable (ha : Judges (Γ.lock flat) a (.univ i)) (hb : Judges (Γ.snoc flat a) b (.univ j))
include ha hb

theorem eliminateType (hz : Judges Γ z (.one .flat a)) :
    Judges Γ (.bind .letFlat z b) (.univ j) :=
  Judges.letFlat (b:=.univ j) (LICS.Mode.refl plain) ha (.typeU _) hb hz

theorem bodyTyped : Judges (Γ.bind (.one .flat a)) (body b) (.univ j) :=
  eliminateType (ha.wkLock (.one .flat a)) (insert hb (.one .flat a)) .here

theorem branchTyped : Judges (Γ.snoc flat a) (branch (body b)) (.univ j) := by
  rw [onBranch]
  exact eliminateType (ha.wkLock a flat) (insert hb a flat)
    (.introFlat (Judges.top (bottom _)))

theorem eliminate (ht : Judges (Γ.snoc flat a) t b) (hz : Judges Γ z (.one .flat a)) :
    Judges Γ (.bind .letFlat z t) (.bind .letFlat z b) := by
  rw [← inst b z]
  exact Judges.letFlat (LICS.Mode.refl plain) ha (bodyTyped ha hb)
    (ht.conv (branchTyped ha hb) (branchBeta _).symm) hz

theorem piTyped : Judges Γ (pi a b) (.univ (max i j)) :=
  .pi (.flat ha) (bodyTyped ha hb)

theorem lamTyped (ht : Judges (Γ.snoc flat a) t b) : Judges Γ (lam a t) (pi a b) := by
  let w := Expr.one .flat a
  exact .lam (.flat ha) (eliminate (ha.wkLock w) (insert hb w) (insert ht w) .here)

omit ha in
theorem appTyped (hf : Judges Γ f (pi a b)) (hx : Judges (Γ.lock flat) x a) :
    Judges Γ (app f x) (Expr.subst 0 x b) := by
  have k := hf.app (.introFlat hx)
  rw [inst] at k
  exact k.conv (hb.inst hx) .letFlat

end
end RSTT.FlatParameters.FlatPi
