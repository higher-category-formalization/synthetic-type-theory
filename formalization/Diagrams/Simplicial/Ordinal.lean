import Foundation.RSTT.Models.Chain

/-!
# Finite ordinals and the interval

The n-simplices of the standard interval are ordered by the length of
the final segment on which the value is one. Precomposition computes
the action on these lengths. All comparisons are constructive.
-/
namespace RSTT.Simplicial.Transfer

variable {m n k d : Nat}

/-- The arrows [m] → [n] of the simplex category. -/
structure Arrow (m n : Nat) where
  fn : Fin (m+1) → Fin (n+1)
  mono : ∀ {i j}, i ≤ j → fn i ≤ fn j

instance : CoeFun (Arrow m n) (fun _ => Fin (m+1) → Fin (n+1)) := ⟨Arrow.fn⟩

namespace Arrow

def id (n : Nat) : Arrow n n := ⟨fun i => i, fun e => e⟩

def comp (g : Arrow n k) (f : Arrow m n) : Arrow m k :=
  ⟨fun i => g (f i), fun e => g.mono (f.mono e)⟩

def vertex (i : Fin (n+1)) : Arrow 0 n := ⟨fun _ => i, fun _ => Fin.le_refl _⟩

@[ext] theorem ext {f g : Arrow m n} (h : ∀ i, f i = g i) : f = g := by
  have e : f.fn = g.fn := funext h
  cases f
  cases g
  cases e
  rfl

end Arrow

namespace Cut

/-- Number of selected entries of an upward closed predicate.
For non-monotone inputs this only measures the final segment from the first hit. -/
def rank : {n : Nat} → (p : Fin n → Prop) → [DecidablePred p] → Fin (n+1)
  | 0, _, _ => 0
  | n+1, p, _ =>
    if p 0 then Fin.last (n+1) else (rank (fun i : Fin n => p i.succ)).castSucc

theorem spec (p : Fin n → Prop) [DecidablePred p] (h : ∀ i j, i ≤ j → p i → p j)
    (i : Fin n) : n ≤ i.val + (rank p).val ↔ p i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [rank]
    split
    next a => exact ⟨fun _ => h 0 i (Fin.zero_le _) a, fun _ => by simp⟩
    next a =>
      cases i using Fin.cases with
      | zero => simp [a]
      | succ j =>
        have e := ih (fun i => p i.succ) (fun i j e => h i.succ j.succ (Fin.succ_le_succ_iff.mpr e)) j
        simp only [Fin.val_succ, Fin.val_castSucc]
        rw [← e]
        constructor <;> intro h <;> omega

theorem le {x y : Fin (n+1)}
    (h : ∀ i : Fin n, n ≤ i.val + x.val → n ≤ i.val + y.val) : x ≤ y := by
  by_cases e : x.val = 0
  · omega
  have := h ⟨n-x.val, by omega⟩ (by simp; omega)
  simp only at this
  omega

theorem ext {x y : Fin (n+1)}
    (h : ∀ i : Fin n, n ≤ i.val + x.val ↔ n ≤ i.val + y.val) : x = y :=
  Fin.le_antisymm (le fun i => (h i).mp) (le fun i => (h i).mpr)

end Cut

namespace Interval

/-- The cut q gives the last q entries of [n] value 1. -/
def step (q : Fin (n+2)) : Arrow n 1 where
  fn i := if n+1 ≤ i.val + q.val then 1 else 0
  mono := by intro i j e; split <;> split <;> first | decide | omega

theorem step_one (q : Fin (n+2)) (i : Fin (n+1)) :
    step q i = 1 ↔ n+1 ≤ i.val + q.val := by
  simp only [step]
  split <;> simp_all

def length (f : Arrow n 1) : Fin (n+2) := Cut.rank fun i => f i = 1

theorem length_spec (f : Arrow n 1) (i : Fin (n+1)) :
    n+1 ≤ i.val + (length f).val ↔ f i = 1 :=
  Cut.spec (fun j => f j = 1) (fun u v e a =>
    (show ∀ x y : Fin 2, x ≤ y → x = 1 → y = 1 by decide) _ _ (f.mono e) a) i

theorem step_length (f : Arrow n 1) : step (length f) = f := by
  apply Arrow.ext
  intro i
  exact (show ∀ x y : Fin 2, (x = 1 ↔ y = 1) → x = y by decide) _ _
    ((step_one (length f) i).trans (length_spec f i))

theorem length_step (q : Fin (n+2)) : length (step q) = q :=
  Cut.ext fun i => (length_spec _ _).trans (step_one q i)

theorem step_order {q r : Fin (n+2)} : q ≤ r ↔ ∀ i, step q i ≤ step r i := by
  constructor
  · intro h i
    apply (show ∀ x y : Fin 2, (x = 1 → y = 1) → x ≤ y by decide)
    rw [step_one, step_one]
    omega
  · intro h
    apply Cut.le
    intro i a
    exact (step_one _ _).mp ((show ∀ x y : Fin 2, x ≤ y → x = 1 → y = 1 by decide)
      _ _ (h i) ((step_one _ _).mpr a))

def pull (f : Arrow m n) (q : Fin (n+2)) : Fin (m+2) :=
  length ((step q).comp f)

theorem pull_spec (f : Arrow m n) (q : Fin (n+2)) (i : Fin (m+1)) :
    m+1 ≤ i.val + (pull f q).val ↔ n+1 ≤ (f i).val + q.val :=
  (length_spec _ _).trans (step_one q (f i))

theorem step_pull (f : Arrow m n) (q : Fin (n+2)) :
    step (pull f q) = (step q).comp f := step_length _

theorem pull_id (q : Fin (n+2)) : pull (.id n) q = q := length_step _

theorem pull_comp (g : Arrow n k) (f : Arrow m n) (q : Fin (k+2)) :
    pull f (pull g q) = pull (g.comp f) q :=
  Cut.ext fun i => (pull_spec _ _ i).trans
    ((pull_spec g q (f i)).trans (pull_spec (g.comp f) q i).symm)

theorem pull_le (f : Arrow m n) {x y : Fin (n+2)} (h : x ≤ y) : pull f x ≤ pull f y := by
  rw [step_order, step_pull, step_pull]
  exact fun i => step_order.mp h (f i)

@[simp] theorem pull_zero (f : Arrow m n) : pull f 0 = 0 :=
  Cut.ext fun i => by rw [pull_spec]; simp; constructor <;> intro h <;> omega

@[simp] theorem pull_last (f : Arrow m n) : pull f (Fin.last (n+1)) = Fin.last (m+1) :=
  Cut.ext fun i => by rw [pull_spec]; simp

end Interval
end RSTT.Simplicial.Transfer
