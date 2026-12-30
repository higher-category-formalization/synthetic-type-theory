import FlatParameters.Rules

/-! Renamings and substitutions are admissible under every accessible
lock suffix. This includes the premises of all three A8 projections. -/
namespace RSTT.FlatParameters
open TT LICS.Mode
variable {Γ Δ Θ : Env} {x y a b : Expr} {μ ν ρ : Mode}

def RenOK (Γ Δ : Env) (r : Ren) :=
  ∀ {i a ρ}, Γ.Entry i ρ a → Δ.Entry (r i) ρ (rename r a)

namespace RenOK
variable {r : Ren}

theorem lock (e : RenOK Γ Δ r) : RenOK (Γ.lock μ) (Δ.lock μ) r :=
  fun {_ _ _} h => e (Env.entry_lock.mp h)

theorem under (e : RenOK Γ Δ r) : RenOK (Γ.snoc μ b) (Δ.snoc μ (rename r b)) (up r) := by
  intro i a ρ h
  cases i with
  | zero =>
    obtain ⟨rfl,v⟩ := Env.entry_zero.mp h
    exact Env.entry_zero.mpr ⟨(ren_wk r _).symm,v⟩
  | succ i =>
    obtain ⟨t,v,rfl⟩ := Env.entry_succ.mp h
    exact Env.entry_succ.mpr ⟨_,e v,(ren_wk r t).symm⟩

theorem weak : RenOK Γ (Γ.snoc μ b) Nat.succ :=
  fun {_ t _} h => Env.entry_succ.mpr ⟨t,h,(rename_succ t).symm⟩

theorem key (h : Cell μ ν) : RenOK (Γ.lock μ) (Γ.lock ν) id := by
  intro i a ρ k
  obtain ⟨l,u,v⟩ := k
  exact ⟨by rw [rename_id]; exact l, u, Γ.frame.post _ (horiz h (LICS.Mode.refl ρ)) v⟩

end RenOK

theorem Judges.ren {r : Ren} (h : Judges Γ x a) (e : RenOK Γ Δ r) :
    Judges Δ (rename r x) (rename r a) := by
  induction h generalizing Δ r <;>
    simp only [rename, ren_fn, ren_inst, ren_ax, ren_ax3, ren_indType, ren_splitType, ren_ax1, ren_idToEquiv, ren_equivType, basic_ren, Expr.power] at *
  case var h => exact Judges.var (e h)
  case typeU => exact .typeU _
  case basic => exact .basic _
  case pi i j => exact .pi (i e) (j e.under)
  case sigma i j => exact .sigma (i e) (j e.under)
  case lam i j => exact .lam (i e) (j e.under)
  case app i j => exact .app (i e) (j e)
  case ap j k l i => exact .ap (i e) (j e) (k e) (l e)
  case expand i j => exact .expand (i e) (j e)
  case pack i j k => exact .pack (i e) (j e) (k e)
  case fst i => exact .fst (i e)
  case snd i => exact .snd (i e)
  case ident i j k => exact .ident (i e) (j e) (k e)
  case refl i => exact .refl (i e)
  case piEta i => simp only [ren_wk]; exact .piEta (i e)
  case sum i j => exact .sum (i e) (j e)
  case trunc i => exact .trunc (i e)
  case pushout i j k l m => exact .pushout (i e) (j e) (k e) (l e) (m e)
  case left i j k => exact .left (i e) (j e) (k e)
  case right i j k => exact .right (i e) (j e) (k e)
  case flat i => exact .flat (i e.lock)
  case introFlat i => exact .introFlat (i e.lock)
  case out i => exact .out (i e)
  case mapFlat i => exact .mapFlat (i e.lock)
  case reprT i => exact .reprT (i e.lock)
  case eps i => exact .eps (i e.lock)
  case tiny i j => exact .tiny (i e.lock) (j e.lock)
  case conv p i j => exact .conv (i e) (j e) (p.ren r)
  case split i j k => exact .split (i e) (j e) (k e)
  case ua i j k => exact .ua (i e) (j e) (k e)
  case ind i j => exact .ind _ (i e) (j e)
  case letFlat c _ _ _ _ i j k l =>
    exact .letFlat c (i e.lock) (j e.under) (by rw [← ren_branch]; exact k e.under) (l e.lock)
  case flatId i j k => exact .flatId (i e.lock) (j e.lock) (k e.lock)

theorem Judges.key (h : Judges (Γ.lock μ) x a) (v : Cell μ ν) :
    Judges (Γ.lock ν) x a := by
  simpa using h.ren (RenOK.key v)

theorem Judges.wk (h : Judges Γ x a) (b : Expr) (μ : Mode := plain) :
    Judges (Γ.snoc μ b) (x.wk 0) (a.wk 0) := by
  simpa only [rename_succ] using h.ren (RenOK.weak (μ:=μ) (b:=b))

theorem Judges.wkLock (h : Judges (Γ.lock ρ) x a) (b : Expr) (μ : Mode := plain) :
    Judges ((Γ.snoc μ b).lock ρ) (x.wk 0) (a.wk 0) := by
  simpa only [rename_succ] using h.ren (RenOK.lock (RenOK.weak (μ:=μ) (b:=b)))

theorem Judges.top (h : Cell μ ν) : Judges ((Γ.snoc μ a).lock ν) (.var 0) (a.wk 0) :=
  .var (Env.entry_lock.mpr (Env.entry_zero.mpr ⟨rfl,by simpa using h⟩))

def SubOK (Γ Δ : Env) (s : Sub) :=
  ∀ {i a ρ}, Γ.Entry i ρ a → Judges (Δ.lock ρ) (s i) (sub s a)

namespace SubOK
variable {s : Sub}
theorem lock (e : SubOK Γ Δ s) : SubOK (Γ.lock μ) (Δ.lock μ) s := by
  intro i a ρ h
  rw [Env.lock_lock]
  exact e (Env.entry_lock.mp h)

theorem under (e : SubOK Γ Δ s) : SubOK (Γ.snoc μ b) (Δ.snoc μ (sub s b)) (lift s) := by
  intro i a ρ h
  cases i with
  | zero =>
    obtain ⟨rfl,v⟩ := Env.entry_zero.mp h
    rw [sub_wk]
    exact Judges.top v
  | succ i =>
    obtain ⟨t,v,rfl⟩ := Env.entry_succ.mp h
    rw [sub_wk]
    exact (e v).wkLock _ _

theorem single (h : Judges (Γ.lock μ) x a) : SubOK (Γ.snoc μ a) Γ (replaceAt 0 x) := by
  intro i b ρ z
  rw [sub_replace]
  cases i with
  | zero =>
    obtain ⟨rfl,v⟩ := Env.entry_zero.mp z
    rw [Expr.sub_wk]; exact h.key v
  | succ i =>
    obtain ⟨t,v,rfl⟩ := Env.entry_succ.mp z
    rw [Expr.sub_wk]
    exact .var (Env.entry_lock.mpr (by simpa using v))

end SubOK

theorem Judges.replace {r : Sub} (h : Judges Γ x a) (e : SubOK Γ Δ r) :
    Judges Δ (sub r x) (sub r a) := by
  induction h generalizing Δ r <;>
    simp only [sub, sub_fn, sub_inst, sub_ax, sub_ax3, sub_indType, sub_splitType, sub_ax1, sub_idToEquiv, sub_equivType, basic_sub, Expr.power] at *
  case var h => exact (e h)
  case typeU => exact .typeU _
  case basic => exact .basic _
  case pi i j => exact .pi (i e) (j e.under)
  case sigma i j => exact .sigma (i e) (j e.under)
  case lam i j => exact .lam (i e) (j e.under)
  case app i j => exact .app (i e) (j e)
  case ap j k l i => exact .ap (i e) (j e) (k e) (l e)
  case expand i j => exact .expand (i e) (j e)
  case pack i j k => exact .pack (i e) (j e) (k e)
  case fst i => exact .fst (i e)
  case snd i => exact .snd (i e)
  case ident i j k => exact .ident (i e) (j e) (k e)
  case refl i => exact .refl (i e)
  case piEta i => simp only [sub_wk]; exact .piEta (i e)
  case sum i j => exact .sum (i e) (j e)
  case trunc i => exact .trunc (i e)
  case pushout i j k l m => exact .pushout (i e) (j e) (k e) (l e) (m e)
  case left i j k => exact .left (i e) (j e) (k e)
  case right i j k => exact .right (i e) (j e) (k e)
  case flat i => exact .flat (i e.lock)
  case introFlat i => exact .introFlat (i e.lock)
  case out i => exact .out (i e)
  case mapFlat i => exact .mapFlat (i e.lock)
  case reprT i => exact .reprT (i e.lock)
  case eps i => exact .eps (i e.lock)
  case tiny i j => exact .tiny (i e.lock) (j e.lock)
  case conv p i j => exact .conv (i e) (j e) (p.subst r)
  case split i j k => exact .split (i e) (j e) (k e)
  case ua i j k => exact .ua (i e) (j e) (k e)
  case ind i j => exact .ind _ (i e) (j e)
  case letFlat c _ _ _ _ i j k l =>
    exact .letFlat c (i e.lock) (j e.under) (by rw [← sub_branch]; exact k e.under) (l e.lock)
  case flatId i j k => exact .flatId (i e.lock) (j e.lock) (k e.lock)

theorem Judges.inst (h : Judges (Γ.snoc μ b) x a) (t : Judges (Γ.lock μ) y b) :
    Judges Γ (Expr.subst 0 y x) (Expr.subst 0 y a) := by
  simpa only [sub_replace] using h.replace (SubOK.single t)

theorem SubOK.comp {r s : Sub} (v : SubOK Γ Δ r) (w : SubOK Δ Θ s) :
    SubOK Γ Θ (sub s ∘ r) := by
  intro i a ρ h
  rw [← sub_sub]
  exact (v h).replace w.lock

end RSTT.FlatParameters
