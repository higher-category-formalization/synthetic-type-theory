import Weighted

/-!
# The ordinal retraction in interval coordinates

The ith coordinate of a simplex a is the length of the final segment on
which a is at least i. At every dimension, the cut of the A.23 lifting
argument raises the first j coordinates and lowers all later ones.
-/
namespace RSTT.Simplicial.Transfer.Geometric
open Weighted Simplex

variable {d m n : Nat}

/-- The two endpoint entries are numbered 0 and d+1. -/
def coord (a : Arrow m d) (i : Nat) : Fin (m+2) :=
  Table.write a ⟨d + 1 - i, by omega⟩

theorem coord_spec (a : Arrow m d) {i : Nat} (hi : i ≤ d+1) (r : Fin (m+1)) :
    m+1 ≤ r.val + (coord a i).val ↔ i ≤ (a r).val := by
  unfold coord
  rw [Table.write_spec]
  simp only
  constructor <;> intro h <;> omega

theorem coord_pull (a : Arrow m d) (f : Arrow n m) (i : Nat) :
    Interval.pull f (coord a i) = coord (a.comp f) i :=
  Table.write_comp _ _ _

private theorem at_max (x y : Fin (m+2)) (r : Fin (m+1)) :
    m+1 ≤ r.val + (if x.val ≤ y.val then y else x).val ↔ m+1 ≤ r.val + x.val ∨ m+1 ≤ r.val + y.val := by
  split
  · exact ⟨Or.inr, fun h => by rcases h with h|h <;> omega⟩
  · exact ⟨Or.inl, fun h => by rcases h with h|h <;> omega⟩

private theorem at_min (x y : Fin (m+2)) (r : Fin (m+1)) :
    m+1 ≤ r.val + (if x.val ≤ y.val then x else y).val ↔ m+1 ≤ r.val + x.val ∧ m+1 ≤ r.val + y.val := by
  split
  · exact ⟨fun h => ⟨h,by omega⟩, And.left⟩
  · exact ⟨fun h => ⟨by omega,h⟩, And.right⟩

variable (j : Fin (d+1)) (a : Arrow m d) (b : Arrow m 2)

/-- On the initial block the cut is union with the first threshold. -/
theorem raise {i : Nat} (h : i ≤ j.val) :
    coord (Clamp.cut j a b) i =
      (if (coord a i).val ≤ (coord b 1).val then coord b 1 else coord a i) := by
  apply Cut.ext
  intro r
  rw [at_max, coord_spec _ (by omega), coord_spec _ (by omega), coord_spec _ (by omega)]
  change i ≤ (Clamp.clip j (a r) (b r)).val ↔ _
  unfold Clamp.clip
  repeat' first | split
  all_goals
    constructor
    · intro p
      by_cases u : i ≤ (a r).val
      · exact Or.inl u
      · exact Or.inr (by omega)
    · rintro (u|u) <;> omega

/-- On the final block the cut is intersection with the second threshold. -/
theorem lower {i : Nat} (h : j.val < i) (hi : i ≤ d+1) :
    coord (Clamp.cut j a b) i =
      (if (coord a i).val ≤ (coord b 2).val then coord a i else coord b 2) := by
  apply Cut.ext
  intro r
  rw [at_min, coord_spec _ hi, coord_spec _ hi, coord_spec _ (by omega)]
  change i ≤ (Clamp.clip j (a r) (b r)).val ↔ _
  unfold Clamp.clip
  repeat' first | split
  all_goals
    constructor
    · intro p
      constructor <;> omega
    · rintro ⟨u,v⟩
      omega

/-- The classifying map selects the two adjacent coordinates. -/
theorem class_first :
    coord ((Clamp.classify j).comp a) 1 = coord a j.val := by
  apply Cut.ext
  intro r
  rw [coord_spec _ (by omega), coord_spec _ (by omega)]
  simp only [Arrow.comp, Clamp.classify]
  split <;> try split
  · change 1 ≤ 0 ↔ _
    constructor <;> intro h <;> omega
  · change 1 ≤ 2 ↔ _
    constructor <;> intro h <;> omega
  · change 1 ≤ 1 ↔ _
    constructor <;> intro h <;> omega

theorem class_second :
    coord ((Clamp.classify j).comp a) 2 = coord a (j.val + 1) := by
  apply Cut.ext
  intro r
  rw [coord_spec _ (by omega), coord_spec _ (by omega)]
  simp only [Arrow.comp, Clamp.classify]
  split <;> try split
  · change 2 ≤ 0 ↔ _
    constructor <;> intro h <;> omega
  · change 2 ≤ 2 ↔ _
    constructor <;> intro h <;> omega
  · change 2 ≤ 1 ↔ _
    constructor <;> intro h <;> omega

theorem pair_encode (v : Arrow m 2) :
    (encode v).val = .pair (.atom (coord v 1)) (.atom (coord v 2)) := rfl

theorem triple_encode (v : Arrow m 3) :
    (encode v).val = .pair (.pair (.atom (coord v 1)) (.atom (coord v 2))) (.atom (coord v 3)) :=
  rfl

end RSTT.Simplicial.Transfer.Geometric
