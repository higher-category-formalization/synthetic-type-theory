import FlatParameters.Map

/-! Uniform translations of the ordinary derivations to higher universes.
The translation shifts J's motive universe along with the universes in
terms. No cumulativity or universe resizing rule is required. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
variable {a b c d f g m p t u x y z : Expr} {i j k : Nat} {Γ Δ : Env}

def opAt (i : Nat) : Binary → Binary
| .ind j => .ind (i+j)
| o => o

def shift (i : Nat) : Expr → Expr
| .univ j => .univ (i+j)
| .bind o a b => .bind o (shift i a) (shift i b)
| .one o x => .one o (shift i x)
| .two o x y => .two (opAt i o) (shift i x) (shift i y)
| .pack s x y => .pack (shift i s) (shift i x) (shift i y)
| t => t

theorem shift_wk (i k : Nat) (x : Expr) : shift i (x.wk k) = (shift i x).wk k := by
  induction x generalizing k <;> simp_all [shift,Expr.wk]

theorem shift_subst (i k : Nat) (x t : Expr) :
    shift i (Expr.subst k x t) = Expr.subst k (shift i x) (shift i t) := by
  induction t generalizing k x <;> simp_all [shift,Expr.subst,shift_wk]
  split <;> simp [shift]

theorem computation (h : Conv x y) (i : Nat) : Conv (shift i x) (shift i y) := by
  induction h with
  | refl => exact .refl _
  | symm _ l => exact .symm l
  | trans _ _ l r => exact .trans l r
  | bind _ _ l r => exact .bind l r
  | one _ l => exact .one l
  | two _ _ l r => exact .two l r
  | pack _ _ _ l r s => exact .pack l r s
  | beta => rw [shift_subst]; exact .beta
  | split => exact .split
  | fst => exact .fst
  | snd => exact .snd
  | ind => exact .ind
  | apRefl => exact .apRefl
  | extract => exact .extract
  | mapFlat => exact .mapFlat
  | letFlat => rw [shift_subst]; exact .letFlat

def Rises (i : Nat) (Γ Δ : Env) :=
  ∀ {k ρ a}, Γ.Entry k ρ a → Δ.Entry k ρ (shift i a)

theorem Rises.snoc (h : Rises i Γ Δ) (a : Expr) :
    Rises i (Γ.bind a) (Δ.bind (shift i a)) := by
  intro k ρ b v
  cases k with
  | zero =>
    obtain ⟨rfl,w⟩ := Env.entry_zero.mp v
    exact Env.entry_zero.mpr ⟨(shift_wk i 0 _).symm,w⟩
  | succ k =>
    obtain ⟨_,e,rfl⟩ := Env.entry_succ.mp v
    exact Env.entry_succ.mpr ⟨_,h e,(shift_wk i 0 _).symm⟩

theorem Rises.lock (h : Rises i Γ Δ) (μ : Mode) : Rises i (Γ.lock μ) (Δ.lock μ) :=
  fun {_ _ _} v => h (Env.entry_lock.mp v)

theorem Rises.empty (i : Nat) (Δ : Env) : Rises i .empty Δ := by
  intro k ρ a v
  have p := v.1
  cases p

def Every (Γ : Env) (t a : Expr) :=
  ∀ ⦃i : Nat⦄ ⦃Δ : Env⦄, Rises i Γ Δ → Judges Δ (shift i t) (shift i a)

theorem Every.closed (h : Every .empty t a) (i : Nat) (Δ : Env) :
    Judges Δ (shift i t) (shift i a) := h (Rises.empty i Δ)

end RSTT.FlatParameters.Derivation
