import Simplicial.Ordinal
import Foundation.RSTT.Models.Shapes

/-!
# Simplicial interpretation of cube values and topes

Each level is the existing finite chain model. A change of degree acts on
every atomic coordinate by precomposition. An arbitrary tope pulls back
in the forward direction, which is what is needed for a subpresheaf.
-/
namespace RSTT.Simplicial.Transfer
open RSTT.Interpretation

universe u v w

/-- A simplicial set with levels in Type u. -/
structure Space where
  level : Nat → Type u
  pull : ∀ {m n}, Arrow m n → level n → level m
  id : ∀ {n} (x : level n), pull (.id n) x = x
  comp : ∀ {l m n} (g : Arrow m n) (f : Arrow l m) (x : level n),
    pull f (pull g x) = pull (g.comp f) x

structure Map (A : Space.{u}) (B : Space.{v}) where
  app : ∀ {n}, A.level n → B.level n
  nat : ∀ {m n} (f : Arrow m n) (x : A.level n), app (A.pull f x) = B.pull f (app x)

variable {A : Space.{u}} {B : Space.{v}} {C : Space.{w}}

def Map.comp (g : Map B C) (f : Map A B) : Map A C where
  app x := g.app (f.app x)
  nat h x := by rw [f.nat, g.nat]

@[ext] theorem Map.ext {f g : Map A B} (e : ∀ {n} (x : A.level n), f.app x = g.app x) : f = g := by
  have h : @f.app = @g.app := by funext n x; exact e x
  cases f
  cases g
  cases h
  rfl

structure Iso (A : Space.{u}) (B : Space.{v}) where
  toMap : Map A B
  inv : Map B A
  left : ∀ {n} (x : A.level n), inv.app (toMap.app x) = x
  right : ∀ {n} (y : B.level n), toMap.app (inv.app y) = y

def standard (d : Nat) : Space where
  level n := Arrow n d
  pull f g := g.comp f
  id _ := rfl
  comp _ _ _ := rfl

variable {m n l k : Nat} {I J : Cube sig}

abbrev Value (n : Nat) := Val (chain n).Carrier

def shift (f : Arrow m n) : Value n → Value m
  | .unit => .unit
  | .atom i => .atom (Interval.pull f i)
  | .pair x y => .pair (shift f x) (shift f y)

theorem shift_id (x : Value n) : shift (.id n) x = x := by
  induction x <;> simp only [shift, *]
  exact congrArg Val.atom (Interval.pull_id _)

theorem shift_comp (g : Arrow m n) (f : Arrow l m) (x : Value n) :
    shift f (shift g x) = shift (g.comp f) x := by
  induction x <;> simp only [shift, *]
  exact congrArg Val.atom (Interval.pull_comp _ _ _)

theorem shift_sorted (f : Arrow m n) {x : Value n} (h : (chain n).Sorted I x) :
    (chain m).Sorted I (shift f x) := by
  induction h with
  | unit => exact .unit
  | atom => exact .atom trivial
  | pair _ _ a b => exact .pair a b

theorem shift_eval (f : Arrow m n) (ρ : (chain n).Env k) (t : Point sig k) :
    shift f ((chain n).eval ρ t) = (chain m).eval (fun i => shift f (ρ i)) t := by
  induction t with
  | var | unit => rfl
  | const c => cases c <;> simp [chain, eval, shift] <;> rfl
  | pair _ _ a b => exact congr (congrArg Val.pair a) b
  | fst t ih | snd t ih =>
    simp only [eval, ← ih]
    cases (chain n).eval ρ t <;> rfl

theorem shift_test (f : Arrow m n) (ρ : (chain n).Env k) (p : Tope sig k)
    (h : (chain n).test ρ p) : (chain m).test (fun i => shift f (ρ i)) p := by
  induction p with
  | top => trivial
  | bot => exact h
  | conj _ _ a b => exact ⟨a h.1, b h.2⟩
  | disj _ _ a b => exact Or.imp a b h
  | eq s t =>
    simp only [test, ← shift_eval]
    exact congrArg (shift f) h
  | rel _ s t =>
    simp only [test, ← shift_eval]
    rw [test] at h
    generalize (chain n).eval ρ s = x at h ⊢
    generalize (chain n).eval ρ t = y at h ⊢
    cases x <;> cases y <;> first | exact h | exact Interval.pull_le f h

theorem shift_contains (f : Arrow m n) {D : Shape I} {x : Value n}
    (h : (chain n).Contains D x) : (chain m).Contains D (shift f x) :=
  ⟨shift_sorted f h.1, shift_test f (fun _ => x) D.pred h.2⟩

def shape (D : Shape I) : Space where
  level n := {x : Value n // (chain n).Contains D x}
  pull f x := ⟨shift f x.val, shift_contains f x.property⟩
  id x := Subtype.ext (shift_id x.val)
  comp g f x := Subtype.ext (shift_comp g f x.val)

def inclusion {D E : Shape I} (i : Shape.Inclusion theory D E) :
    Map (shape D) (shape E) where
  app {n} x := ⟨x.val, (chain_models n).inclusion i x.property⟩
  nat _ _ := rfl

end RSTT.Simplicial.Transfer
