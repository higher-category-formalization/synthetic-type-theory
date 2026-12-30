import Foundation.RSTT.Models.Coordinates
import Foundation.RSTT.Models.Ranks
import Foundation.RSTT.Models.Unions

/-!
# Separating the faces of a simplex

Repeat exactly one rank in the augmented coordinate chain. This gives
a point on just the indicated face and detects which face a horn omits.
-/
namespace RSTT.Simplicial

open Chain
variable {n : Nat}

/-- In every positive dimension, membership of an entire face in a
horn is derivable exactly when that face was retained. -/
theorem faceInHorn_iff (k i : Fin (n+2)) :
    Nonempty (Shape.Inclusion theory (face (n+1) i) (horn (n+1) k)) ↔ i ≠ k := by
  refine ⟨?_, fun h => ⟨faceInHorn (n+1) k i h⟩⟩
  rintro ⟨d⟩ rfl
  have only (j : Fin (n+2)) :
      (chain n).Contains (face (n+1) j) (tuple (ranks i)) ↔ j = i :=
    (tuple_face (ranks i) (ranks_zero i) (ranks_last i) (ranks_mono i) j).trans
      (ranks_repeat i j)
  obtain ⟨j, ne, h⟩ := contains_horn.mp ((chain_models n).inclusion d ((only i).mpr rfl))
  exact ne ((only j).mp h)

theorem boundary_not_horn (k : Fin (n+2)) :
    ¬ Nonempty (Shape.Inclusion theory (boundary (n+1)) (horn (n+1) k)) := by
  rintro ⟨d⟩
  exact (faceInHorn_iff k k).mp ⟨(faceInBoundary _ k).trans d⟩ rfl

theorem hornInHorn_iff (k j : Fin (n+2)) :
    Nonempty (Shape.Inclusion theory (horn (n+1) k) (horn (n+1) j)) ↔ k = j := by
  constructor
  · rintro ⟨d⟩
    by_cases h : j = k
    · exact h.symm
    · exact False.elim ((faceInHorn_iff j j).mp ⟨(faceInHorn _ k j h).trans d⟩ rfl)
  · rintro rfl
    exact ⟨.refl _⟩

end RSTT.Simplicial
