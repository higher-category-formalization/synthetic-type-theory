import Std

/-!
# A chain with one repeated adjacent value

The augmented coordinates of a simplex run from 0 to 1. Numbering faces
from the opposite end puts the equality for face k at position k.rev.
Collapsing exactly this step produces a witness on that face alone.
-/
namespace RSTT.Simplicial.Chain

variable {n : Nat}

def ranks (k : Fin (n+2)) (j : Fin (n+3)) : Fin (n+2) :=
  ⟨if j.val ≤ k.rev.val then j.val else j.val - 1, by
    split
    · rename_i h
      exact Nat.lt_of_le_of_lt h k.rev.isLt
    · rename_i h
      have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_not_le h)
      exact Nat.lt_of_lt_of_le (Nat.sub_lt pos (Nat.succ_pos 0)) (Nat.le_of_lt_succ j.isLt)⟩

@[simp] theorem ranks_zero (k : Fin (n+2)) : ranks k 0 = 0 := by
  apply Fin.ext
  change (if 0 ≤ k.rev.val then 0 else 0 - 1) = (0 : Nat)
  rw [ite_eq_left (Nat.zero_le _)]

@[simp] theorem ranks_last (k : Fin (n+2)) :
    ranks k (Fin.last (n+2)) = Fin.last (n+1) := by
  apply Fin.ext
  change (if n+2 ≤ k.rev.val then n+2 else n+2 - 1) = n+1
  rw [ite_eq_right (Nat.not_le_of_gt k.rev.isLt)]
  rfl

theorem ranks_mono (k i : Fin (n+2)) : ranks k i.castSucc ≤ ranks k i.succ := by
  apply Fin.le_def.mpr
  simp only [ranks, Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel]
  apply Nat.le_trans (m := i.val)
  · split
    · exact Nat.le_refl _
    · exact Nat.sub_le _ _
  · split
    · exact Nat.le_succ _
    · exact Nat.le_refl _

private theorem adjacent (a b : Nat) :
    (if a ≤ b then a else a - 1) = (if a+1 ≤ b then a+1 else a) ↔ a = b := by
  rcases Nat.lt_trichotomy a b with h | rfl | h
  · rw [ite_eq_left (Nat.le_of_lt h), ite_eq_left (Nat.add_one_le_of_lt h)]
    exact iff_of_false (Nat.ne_of_lt (Nat.lt_succ_self a)) (Nat.ne_of_lt h)
  · rw [ite_eq_left (Nat.le_refl _), ite_eq_right (Nat.not_add_one_le_self _)]
  · rw [ite_eq_right (Nat.not_le_of_gt h), ite_eq_right (Nat.not_le_of_gt (Nat.lt_add_one_of_lt h))]
    have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) h
    exact iff_of_false (Nat.ne_of_lt (Nat.sub_lt pos (Nat.succ_pos 0))) (Ne.symm (Nat.ne_of_lt h))

theorem ranks_repeat (k i : Fin (n+2)) :
    ranks k i.rev.castSucc = ranks k i.rev.succ ↔ i = k := by
  rw [Fin.ext_iff]
  simp only [ranks, Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel]
  rw [adjacent]
  exact Fin.ext_iff.symm.trans Fin.rev_inj

end RSTT.Simplicial.Chain
