import Simplicial.Shapes
import Foundation.RSTT.Models.Coordinates
import Foundation.RSTT.Models.Unions

/-!
# A natural comparison in every dimension

Write w for the augmented coordinates 0, t_d, …, t₁, 1. Given a monotone
map a : [n] → [d], the jth coordinate is the final segment cut out by
d < a(i) + j. Reading the same table by rows recovers a.
-/
namespace RSTT.Simplicial.Transfer
open RSTT.Interpretation

variable {m n d : Nat}

namespace Table

def write (a : Arrow n d) (j : Fin (d+2)) : Fin (n+2) :=
  Cut.rank fun i => d+1 ≤ (a i).val + j.val

theorem write_spec (a : Arrow n d) (j : Fin (d+2)) (i : Fin (n+1)) :
    n+1 ≤ i.val + (write a j).val ↔ d+1 ≤ (a i).val + j.val :=
  Cut.spec (fun k => d+1 ≤ (a k).val + j.val)
    (fun u v h p => by have := a.mono h; omega) i

theorem write_zero (a : Arrow n d) : write a 0 = 0 :=
  Cut.ext fun i => by rw [write_spec]; simp; constructor <;> intro h <;> omega

theorem write_last (a : Arrow n d) : write a (Fin.last (d+1)) = Fin.last (n+1) :=
  Cut.ext fun i => by rw [write_spec]; simp

theorem write_mono (a : Arrow n d) (j : Fin (d+1)) :
    write a j.castSucc ≤ write a j.succ := by
  apply Cut.le
  intro i p
  rw [write_spec] at p ⊢
  simp only [Fin.val_succ, Fin.val_castSucc] at *
  omega

theorem write_comp (a : Arrow n d) (f : Arrow m n) (j : Fin (d+2)) :
    Interval.pull f (write a j) = write (a.comp f) j :=
  Cut.ext fun i => by rw [Interval.pull_spec, write_spec, write_spec]; rfl

theorem write_inj {a b : Arrow n d} (h : ∀ j, write a j = write b j) : a = b := by
  apply Arrow.ext
  intro i
  apply Cut.ext
  intro j
  have k := (write_spec a j.succ.castSucc i).symm.trans
    (by rw [h, write_spec b j.succ.castSucc i] :
      n+1 ≤ i.val + (write a j.succ.castSucc).val ↔ d+1 ≤ (b i).val + j.succ.castSucc.val)
  simp only [Fin.val_castSucc, Fin.val_succ] at k
  constructor
  · intro g
    have := k.mp (by omega)
    omega
  · intro g
    have := k.mpr (by omega)
    omega

variable (w : Fin (d+2) → Fin (n+2))
  (lo : w 0 = 0) (hi : w (Fin.last (d+1)) = Fin.last (n+1))
  (mono : ∀ j : Fin (d+1), w j.castSucc ≤ w j.succ)

private theorem compare (j k : Fin (d+2)) (h : j ≤ k)
    (step : ∀ i : Fin (d+1), w i.castSucc ≤ w i.succ) : w j ≤ w k := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero =>
    have e : j = ⟨0,hk⟩ := Fin.le_antisymm h (Fin.zero_le j)
    rw [e]
    exact Fin.le_refl _
  | succ k ih =>
    by_cases e : j = ⟨k+1,hk⟩
    · rw [e]
      exact Fin.le_refl _
    have p := step ⟨k, by omega⟩
    change j.val ≤ k+1 at h
    have e' : j.val ≠ k+1 := fun a => e (Fin.ext a)
    exact Fin.le_trans (ih (by omega) (by change j.val ≤ k; omega)) p

include mono in
private theorem upward (i : Fin (n+1)) (j k : Fin d) (h : j ≤ k)
    (p : n+1 ≤ i.val + (w j.succ.castSucc).val) : n+1 ≤ i.val + (w k.succ.castSucc).val :=
  Nat.le_trans p (Nat.add_le_add_left
    (compare w j.succ.castSucc k.succ.castSucc (Nat.succ_le_succ h) mono) _)

def read (h : ∀ i : Fin (d+1), w i.castSucc ≤ w i.succ) : Arrow n d where
  fn i := Cut.rank (fun j : Fin d => n+1 ≤ i.val + (w j.succ.castSucc).val)
  mono := by
    intro i k e
    apply Cut.le
    intro j
    rw [Cut.spec _ (upward w h i), Cut.spec _ (upward w h k)]
    omega

include lo hi mono in
theorem write_read (j : Fin (d+2)) : write (read w mono) j = w j := by
  cases j using Fin.lastCases with
  | last => exact (write_last _).trans hi.symm
  | cast j =>
    cases j using Fin.cases with
    | zero => exact (write_zero _).trans lo.symm
    | succ k =>
      apply Cut.ext
      intro i
      rw [write_spec]
      have e := Cut.spec _ (upward w mono i) k
      change d ≤ k.val + (read w mono i).val ↔ _ at e
      simp only [Fin.val_castSucc, Fin.val_succ]
      rw [← e]
      constructor <;> intro h <;> omega

theorem omit_iff (a : Arrow n d) (j : Fin (d+1)) :
    write a j.rev.castSucc = write a j.rev.succ ↔ ∀ i, a i ≠ j := by
  constructor
  · intro e i h
    have k := write_spec a j.rev.castSucc i
    rw [e, h] at k
    have t := write_spec a j.rev.succ i
    rw [h] at t
    simp only [Fin.val_castSucc, Fin.val_rev, Fin.val_succ] at k t
    have := k.mp (t.mpr (by omega))
    omega
  · intro e
    apply Cut.ext
    intro i
    rw [write_spec, write_spec]
    simp only [Fin.val_castSucc, Fin.val_rev, Fin.val_succ]
    have := e i
    constructor <;> intro h <;> omega

end Table
end RSTT.Simplicial.Transfer
