import Std

/-!
Experiment 2. A single family of proof trees for several judgments.
The context has n variables of type B. B has a constant, and a family F over B has a section s.
The fragment tests dependent indices, regularity, and typed substitution.
There is no general telescope, conversion, or extension binder here.
-/

namespace Proto.Derivation

inductive Tm (n : Nat) where
  | var : Fin n → Tm n
  | star
  | sec : Tm n → Tm n

inductive Ty (n : Nat) where
  | base : Ty n
  | fiber : Tm n → Ty n

inductive Judgment where
  | ty : Ty n → Judgment
  | tm : Tm n → Ty n → Judgment
  | eq : Tm n → Tm n → Ty n → Judgment

inductive D : Judgment → Type where
  | base (n : Nat) : D (.ty (.base : Ty n))
  | fiber {a : Tm n} : D (.tm a .base) → D (.ty (.fiber a))
  | var (i : Fin n) : D (.tm (.var i) .base)
  | star (n : Nat) : D (.tm (.star : Tm n) .base)
  | sec {a : Tm n} : D (.tm a .base) → D (.tm (.sec a) (.fiber a))
  | refl {a : Tm n} {A : Ty n} : D (.tm a A) → D (.eq a a A)
  | symm {a b : Tm n} {A : Ty n} : D (.eq a b A) → D (.eq b a A)
  | trans {a b c : Tm n} {A : Ty n} : D (.eq a b A) → D (.eq b c A) → D (.eq a c A)

def Derivable (J : Judgment) : Prop := Nonempty (D J)

-- One motive lets each judgment return different evidence.
def Regular : Judgment → Type
  | .ty _ => Unit
  | .tm _ A => D (.ty A)
  | .eq a b A => D (.tm a A) × D (.tm b A)

def D.regular {J : Judgment} : D J → Regular J
  | .base _ | .fiber _ => ()
  | .var _ | .star _ => .base _
  | .sec h => .fiber h
  | .refl h => (h, h)
  | .symm h => h.regular.swap
  | .trans h k => (h.regular.1, k.regular.2)

def Tm.subst (σ : Fin n → Tm m) : Tm n → Tm m
  | .var i => σ i
  | .star => .star
  | .sec a => .sec (a.subst σ)

def Ty.subst (σ : Fin n → Tm m) : Ty n → Ty m
  | .base => .base
  | .fiber a => .fiber (a.subst σ)

def Judgment.arity : Judgment → Nat
  | @ty n _ | @tm n _ _ | @eq n _ _ _ => n

def Judgment.subst (J : Judgment) (σ : Fin J.arity → Tm m) : Judgment :=
  match J with
  | .ty A => .ty (A.subst σ)
  | .tm a A => .tm (a.subst σ) (A.subst σ)
  | .eq a b A => .eq (a.subst σ) (b.subst σ) (A.subst σ)

-- This transformation produces another tree. Substitution acts on the
-- argument of F as well as the term inhabiting that fiber.
def D.subst {J : Judgment} : D J → (σ : Fin J.arity → Tm m) →
    (∀ i, D (.tm (σ i) .base)) → D (J.subst σ)
  | .base _, _, _ => .base _
  | .fiber a, σ, h => .fiber (a.subst σ h)
  | .var i, _, h => h i
  | .star _, _, _ => .star _
  | .sec a, σ, h => .sec (a.subst σ h)
  | .refl a, σ, h => .refl (a.subst σ h)
  | .symm a, σ, h => .symm (a.subst σ h)
  | .trans a b, σ, h => .trans (a.subst σ h) (b.subst σ h)

theorem Derivable.subst {J : Judgment} (d : Derivable J) (σ : Fin J.arity → Tm m)
    (h : ∀ i, D (.tm (σ i) .base)) : Derivable (J.subst σ) := by
  obtain ⟨p⟩ := d
  exact ⟨p.subst σ h⟩

-- Substituting the constant closes both the section and its fiber.
example (i : Fin n) :
    ((D.sec (.var i)).subst (fun _ => .star) (fun _ => .star 0)).regular =
      D.fiber (.star 0) := rfl

-- A size function distinguishes two trees that prove the very same judgment.
def D.size {J : Judgment} : D J → Nat
  | .base _ | .var _ | .star _ => 1
  | .fiber a | .sec a | .refl a | .symm a => a.size + 1
  | .trans a b => a.size + b.size + 1

theorem D.size_pos {J : Judgment} (d : D J) : 0 < d.size := by
  induction d <;> simp [D.size]

example (i : Fin n) :
    (D.refl (.sec (.var i))).size ≠ (D.symm (.refl (.sec (.var i)))).size := by
  simp [D.size]

end Proto.Derivation
