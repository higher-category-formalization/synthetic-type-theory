module

public import Mathlib.Order.Hom.BoundedLattice

@[expose] public section
/-! A finite argument for the form of a simplex probe.

Let interval-valued tests on each simplex be comparable in the
pointwise order. Assume the coordinate functions are tests, tests
can forget an inserted coordinate, and all tests are Boolean at
vertices. No condition on the values in the interior is imposed.
Every test is then a coordinate or an endpoint.
-/

namespace RSTT.Threshold
universe u
variable {A : Type u} [Lattice A] [BoundedOrder A]

/-- Indices 1 through n are the coordinates. Index 0 and indices
past n return the upper and lower endpoints respectively. -/
structure Simplex (A : Type u) [Lattice A] [BoundedOrder A] (n : ℕ) where
  atIndex : ℕ → A
  decreasing : Antitone atIndex
  first : atIndex 0 = ⊤
  last : ∀ k, n < k → atIndex k = ⊥

variable {n k : ℕ}

namespace Simplex

@[ext] theorem ext {x y : Simplex A n} (e : ∀ i, x.atIndex i = y.atIndex i) : x = y := by
  have h := funext e
  cases x
  cases y
  congr

def vertex (k : ℕ) (hk : k ≤ n) : Simplex A n where
  atIndex i := if i ≤ k then ⊤ else ⊥
  decreasing := by
    intro i j hij
    dsimp
    split
    · rename_i h
      rw [ite_eq_left (hij.trans h)]
    · exact bot_le
  first := ite_eq_left (Nat.zero_le _)
  last i h := ite_eq_right (by omega)

def erase (hk : k ≤ n) (x : Simplex A (n+1)) : Simplex A n where
  atIndex i := x.atIndex (if i ≤ k then i else i+1)
  decreasing := by
    intro i j h
    apply x.decreasing
    split <;> split <;> omega
  first := by simp [x.first]
  last i h := by
    apply x.last
    split <;> omega

def insert (hk : k ≤ n) (x : Simplex A n) (z : A)
    (hl : x.atIndex (k+1) ≤ z) (hr : z ≤ x.atIndex k) : Simplex A (n+1) where
  atIndex i := if i ≤ k then x.atIndex i else if i = k+1 then z else x.atIndex (i-1)
  decreasing := by
    intro i j hij
    dsimp
    split_ifs with a b c d e <;> first
      | exact le_rfl
      | exact x.decreasing (by omega)
      | exact hr.trans (x.decreasing (by omega))
      | exact (x.decreasing (by omega)).trans hl
  first := by simp [x.first]
  last i h := by
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact x.last _ (by omega)

theorem erase_insert (hk : k ≤ n) (x : Simplex A n) (z : A)
    (hl : x.atIndex (k+1) ≤ z) (hr : z ≤ x.atIndex k) :
    erase hk (insert hk x z hl hr) = x := by
  ext i
  change (if (if i ≤ k then i else i+1) ≤ k then _ else _) = _
  by_cases hi : i ≤ k
  · simp [hi]
  · simp [hi,show ¬i+1 ≤ k by omega,show i ≠ k by omega]

theorem inserted (hk : k ≤ n) (x : Simplex A n) (z : A)
    (hl : x.atIndex (k+1) ≤ z) (hr : z ≤ x.atIndex k) :
    (insert hk x z hl hr).atIndex (k+1) = z := by simp [insert]

end Simplex

open Simplex

structure Tests (A : Type u) [Lattice A] [BoundedOrder A] where
  accepts : ∀ {n}, (Simplex A n → A) → Prop
  coord : ∀ {n} (k : ℕ) (_ : 0 < k) (_ : k ≤ n),
    accepts (fun x : Simplex A n => x.atIndex k)
  delete : ∀ {n k} (hk : k ≤ n) (f : Simplex A n → A), accepts f → accepts (f ∘ erase hk)
  compare : ∀ {n} (f g : Simplex A n → A), accepts f → accepts g → f ≤ g ∨ g ≤ f
  endpoints : ∀ {n} (f : Simplex A n → A), accepts f →
    ∀ k (hk : k ≤ n), f (vertex k hk) = ⊥ ∨ f (vertex k hk) = ⊤

namespace Tests
variable (T : Tests A) {f g : Simplex A n → A}

theorem cut (h : T.accepts f) (hk : k ≤ n) :
    (∀ (x : Simplex A n) (z : A), x.atIndex (k+1) ≤ z → z ≤ x.atIndex k → f x ≤ z) ∨
    (∀ (x : Simplex A n) (z : A), x.atIndex (k+1) ≤ z → z ≤ x.atIndex k → z ≤ f x) := by
  have u := T.compare _ _ (T.delete hk _ h) (T.coord (k+1) (by omega) (by omega))
  rcases u with u | u
  · left
    intro x z l r
    have e := u (insert hk x z l r)
    simpa only [Function.comp_apply,erase_insert,inserted] using e
  · right
    intro x z l r
    have e := u (insert hk x z l r)
    simpa only [Function.comp_apply,erase_insert,inserted] using e

variable [Nontrivial A]

theorem below (h : T.accepts f) (hk : k ≤ n) (v : f (vertex k hk) = ⊥) (x : Simplex A n) :
    f x ≤ x.atIndex (k+1) := by
  rcases T.cut h hk with c|c
  · exact c x _ le_rfl (x.decreasing (by omega))
  · have u := c (vertex k hk) ⊤ le_top (by simp [vertex])
    rw [v] at u
    exact (top_ne_bot (le_bot_iff.mp u)).elim

theorem above (h : T.accepts f) (hk : k ≤ n) (v : f (vertex k hk) = ⊤) (x : Simplex A n) :
    x.atIndex k ≤ f x := by
  rcases T.cut h hk with c|c
  · have u := c (vertex k hk) ⊥ (by simp [vertex]) bot_le
    rw [v] at u
    exact (top_ne_bot (le_bot_iff.mp u)).elim
  · exact c x _ (x.decreasing (by omega)) le_rfl

theorem bound_or_coordinate (h : T.accepts f) (k : ℕ) (hk : k ≤ n+1) :
    (∀ x, f x ≤ x.atIndex k) ∨ ∃ j < k, ∀ x, f x = x.atIndex j := by
  induction k with
  | zero =>
    left
    intro x
    rw [x.first]
    exact le_top
  | succ k ih =>
    have s : k ≤ n := by omega
    rcases ih (by omega) with u | ⟨j,l,r⟩
    · rcases T.endpoints f h k s with b | b
      · exact Or.inl (T.below h s b)
      · exact Or.inr ⟨k,by omega,fun x => le_antisymm (u x) (T.above h s b x)⟩
    · exact Or.inr ⟨j,by omega,r⟩

theorem coordinate (h : T.accepts f) : ∃ j ≤ n+1, ∀ x, f x = x.atIndex j := by
  rcases T.bound_or_coordinate h _ (le_refl (n+1)) with u|⟨j,l,r⟩
  · refine ⟨n+1,le_rfl,fun x => le_antisymm (u x) ?_⟩
    rw [x.last _ (by omega)]
    exact bot_le
  · exact ⟨j,l.le,r⟩

theorem le_of_vertices (hf : T.accepts f) (hg : T.accepts g)
    (h : ∀ k (hk : k ≤ n), f (vertex k hk) ≤ g (vertex k hk)) : f ≤ g := by
  obtain ⟨i,hi,u⟩ := T.coordinate hf
  obtain ⟨j,hj,v⟩ := T.coordinate hg
  have r : j ≤ i := by
    by_contra t
    have e := h i (by omega)
    rw [u,v] at e
    simp [vertex,t] at e
  intro x
  rw [u,v]
  exact x.decreasing r

theorem determined (hf : T.accepts f) (hg : T.accepts g)
    (h : ∀ k (hk : k ≤ n), f (vertex k hk) = g (vertex k hk)) : f = g :=
  le_antisymm (T.le_of_vertices hf hg (fun k r => (h k r).le))
    (T.le_of_vertices hg hf (fun k r => (h k r).ge))

end Tests
end RSTT.Threshold
end
