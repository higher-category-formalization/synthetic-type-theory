import FlatParameters.Operations

/-! The TT type telescope and the LICS accessibility component have the
same length. The latter stores only a marker type at each extension.
`SameUse` relates it to LICS telescopes with arbitrary actual types. -/
namespace RSTT.FlatParameters
open TT LICS.Mode

structure Env where
  types : TT.Context
  frame : LICS.Ctx types.length

namespace Env
def empty : Env := ⟨[], .empty⟩
def lock (Γ : Env) (μ : Mode) : Env := ⟨Γ.types, Γ.frame.lock μ⟩
def snoc (Γ : Env) (μ : Mode) (a : Expr) : Env :=
  ⟨a :: Γ.types, Γ.frame.snoc μ .one⟩
def bind (Γ : Env) (a : Expr) := Γ.snoc plain a

def use (Γ : Env) (i : Nat) (ρ : Mode) : Prop :=
  ∃ h : i < Γ.types.length, Γ.frame.use ⟨i,h⟩ ρ

def Entry (Γ : Env) (i : Nat) (ρ : Mode) (a : Expr) : Prop :=
  lookup Γ.types i = some a ∧ Γ.use i ρ

def SameUse (Γ : Env) (Δ : LICS.Ctx Γ.types.length) : Prop :=
  ∀ i μ, Γ.frame.use i μ ↔ Δ.use i μ

variable {Γ : Env} {Δ : LICS.Ctx Γ.types.length} {i : Nat} {μ ν ρ : Mode} {a b : Expr}

theorem SameUse.lock (h : Γ.SameUse Δ) (μ : Mode) : (Γ.lock μ).SameUse (Δ.lock μ) :=
  fun i ν => h i (μ ⋆ ν)

theorem SameUse.snoc (h : Γ.SameUse Δ) (μ : Mode) (A : LICS.Expr Γ.types.length) (a : Expr) :
    (Γ.snoc μ a).SameUse (Δ.snoc μ A) := by
  intro i ν
  change Fin (Γ.types.length+1) at i
  cases i using Fin.cases
  · exact Iff.rfl
  · exact h _ ν

theorem use_zero : (Γ.snoc μ a).use 0 ν ↔ Cell μ ν := by
  constructor
  · rintro ⟨_,k⟩; exact k
  · exact fun k => ⟨Nat.zero_lt_succ _, k⟩

theorem use_succ : (Γ.snoc μ a).use (i+1) ν ↔ Γ.use i ν := by
  constructor
  · rintro ⟨e,k⟩; exact ⟨Nat.lt_of_succ_lt_succ e,k⟩
  · rintro ⟨e,k⟩; exact ⟨Nat.succ_lt_succ e,k⟩

theorem entry_zero : (Γ.snoc μ b).Entry 0 ν a ↔ b.wk 0 = a ∧ Cell μ ν :=
  and_congr (Iff.intro Option.some.inj (congrArg some)) use_zero

theorem entry_succ : (Γ.snoc μ b).Entry (i+1) ν a ↔
    ∃ t, Γ.Entry i ν t ∧ t.wk 0 = a := by
  change ((lookup Γ.types i).map (Expr.wk 0) = some a ∧ _) ↔ _
  rw [Option.map_eq_some_iff, use_succ]
  unfold Entry
  grind

theorem division : ((Γ.snoc μ a).lock ν).use 0 ρ ↔ Cell μ (ν ⋆ ρ) :=
  use_zero

theorem entry_lock : (Γ.lock μ).Entry i ρ a ↔ Γ.Entry i (μ ⋆ ρ) a := Iff.rfl

@[simp] theorem lock_id (Γ : Env) : Γ.lock plain = Γ := rfl
theorem lock_lock (Γ : Env) (μ ν : Mode) : (Γ.lock μ).lock ν = Γ.lock (μ ⋆ ν) := by
  simp [lock, LICS.Ctx.lock_lock]

end Env

/-! `underlying` sends g : B → R A to the composite ε ∘ gᴵ.
The expression for gᴵ is a function, applied to the newest Bᴵ variable. -/
def powMap (b g : Expr) := Expr.bind .lam b.power (.bind .lam (.basic .interval)
  (.two .app ((g.wk 0).wk 0) (.two .app (.var 1) (.var 0))))

def underlying (a b : Expr) := Expr.bind .lam (b.fn (.one .repr a))
  (.bind .lam (b.wk 0).power (.two .app (.one .eps ((a.wk 0).wk 0))
    (.two .app (powMap ((b.wk 0).wk 0) (.var 1)) (.var 0))))

def source (a b : Expr) := Expr.one .flat (b.fn (.one .repr a))
def target (a b : Expr) := Expr.one .flat (b.power.fn a)
def action (a b : Expr) := Expr.one .mapFlat (underlying a b)
def fiber (d f y : Expr) := Expr.bind .sigma d
  (.two .ident (.two .app (f.wk 0) (.var 0)) (y.wk 0))
def invertible (d r f : Expr) :=
  Expr.bind .pi r (contraction (fiber (d.wk 0) (f.wk 0) (.var 0)))
def axiom8 (a b : Expr) := invertible (source a b) (target a b) (action a b)

theorem ren_action (r : Ren) (a b : Expr) :
    rename r (action a b) = action (rename r a) (rename r b) := by
  simp only [action, underlying, powMap, Expr.power, ren_fn, rename, ren_wk]
  rfl

theorem sub_action (s : Sub) (a b : Expr) :
    sub s (action a b) = action (sub s a) (sub s b) := by
  simp only [action, underlying, powMap, Expr.power, sub_fn, sub, sub_wk]
  rfl

theorem ren_fiber (r : Ren) (d f y : Expr) :
    rename r (fiber d f y) = fiber (rename r d) (rename r f) (rename r y) := by
  simp only [fiber, rename, ren_wk]; rfl

theorem sub_fiber (s : Sub) (d f y : Expr) :
    sub s (fiber d f y) = fiber (sub s d) (sub s f) (sub s y) := by
  simp only [fiber, sub, sub_wk]; rfl

theorem ren_ax (r : Ren) (a b : Expr) :
    rename r (axiom8 a b) = axiom8 (rename r a) (rename r b) := by
  simp only [axiom8, invertible, contraction, source, target, Expr.power, rename, ren_wk,
    ren_fiber, ren_fn, ren_action]
  rfl

theorem sub_ax (s : Sub) (a b : Expr) :
    sub s (axiom8 a b) = axiom8 (sub s a) (sub s b) := by
  simp only [axiom8, invertible, contraction, source, target, Expr.power, sub, sub_wk,
    sub_fiber, sub_fn, sub_action]
  rfl
end RSTT.FlatParameters
