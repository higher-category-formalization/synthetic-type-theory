import FlatParameters.Structural

/-! Even an occurrence hidden under binders must be available at the
lock of the enclosing operation. -/
namespace RSTT.FlatParameters
open TT LICS.Mode
variable {Γ : Env} {a b d r x y f p : Expr} {i j : Nat}

def mentions (i : Nat) : Expr → Prop
  | .var j => i = j
  | .bind _ a t => mentions i a ∨ mentions (i+1) t
  | .one _ t => mentions i t
  | .two _ t u => mentions i t ∨ mentions i u
  | .pack s t u => mentions i s ∨ mentions i t ∨ mentions i u
  | _ => False

theorem Env.useFlat (h : Γ.use i flat) : Γ.use i plain := by
  obtain ⟨l,v⟩ := h
  exact ⟨l,Γ.frame.post _ (bottom plain) v⟩

theorem Judges.support (h : Judges Γ x a) (u : mentions i x) : Γ.use i plain := by
  induction h generalizing i <;> try simp only [mentions] at u
  case var h => subst i; exact h.2
  case pi l r | sigma l r | lam l r =>
    exact u.elim (fun h => l h) (fun h => Env.use_succ.mp (r h))
  case split l _ r | ua l r _ | app l r | sum l r | ind l r =>
    exact u.elim (fun h => l h) (fun h => r h)
  case ap l _ _ r | ident _ l r | left _ l r | right _ l r | pushout _ _ _ l r =>
    exact u.elim (fun h => l h) (fun h => r h)
  case pack s l r => exact u.elim (fun h => s h) (fun h => h.elim (fun z => l z) (fun z => r z))
  case tiny l r | flatId _ l r => exact Env.useFlat (u.elim (fun h => l h) (fun h => r h))
  case flat k | introFlat k | mapFlat k | reprT k | eps k => exact Env.useFlat (k u)
  case letFlat γ _ _ _ _ _ _ _ c _ _ _ _ _ _ l r =>
    rcases u with u | u
    · obtain ⟨e,v⟩ := r u
      exact ⟨e,γ.frame.post _ (horiz c (LICS.Mode.refl plain)) v⟩
    · exact Env.use_succ.mp (l u)
  case conv k _ | expand _ k | fst k | snd k | refl k | piEta k | trunc k | out k => exact k u

/-- Precisely the parameter positions whose typing premise adds a lock. -/
inductive Locked : Expr → Expr → Prop
| flat {a : Expr} : Locked a (.one .flat a)
| box {a : Expr} : Locked a (.one .introFlat a)
| map {f : Expr} : Locked f (.one .mapFlat f)
| repr {a : Expr} : Locked a (.one .repr a)
| eps {a : Expr} : Locked a (.one .eps a)
| first {a b : Expr} : Locked a (.two .tiny a b)
| second {a b : Expr} : Locked b (.two .tiny a b)
| start {x y : Expr} : Locked x (.two .flatId x y)
| finish {x y : Expr} : Locked y (.two .flatId x y)

theorem Judges.locked (h : Judges Γ x a) (p : Locked y x) (u : mentions i y) :
    Γ.use i .flat := by
  induction h with
  | expand _ _ _ ih | conv _ _ _ ih _ => exact ih p
  | flat t | introFlat t | mapFlat t | reprT t | eps t =>
    cases p; exact t.support u
  | tiny s t => cases p with
    | first => exact s.support u
    | second => exact t.support u
  | flatId _ s t => cases p with
    | start => exact s.support u
    | finish => exact t.support u
  | _ => cases p

theorem unavailable (h : ¬ Γ.use i flat) (p : Locked y x) (u : mentions i y) :
    ¬ Judges Γ x a :=
  fun k => h (k.locked p u)

theorem blocked (p : Locked y x) (u : mentions 0 y) : ¬ Judges (Γ.bind b) x a :=
  unavailable (fun h => (by decide : ¬ Cell plain flat) (Env.use_zero.mp h)) p u

end RSTT.FlatParameters
