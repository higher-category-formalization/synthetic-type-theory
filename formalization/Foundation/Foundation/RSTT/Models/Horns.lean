import Foundation.RSTT.Models.Chain
import Foundation.RSTT.Models.Shapes
import Foundation.RSTT.Simplicial.Boundary

/-!
# The two inner horns of the 3-simplex

In the same coordinate order (a,b,c), face 1 imposes b = a and face 2
imposes c = b. Interior ranks of the four-element chain separate these
faces without meeting either outer face.
-/

namespace RSTT.Simplicial

private def triple (a b c : Fin 4) : Interpretation.Val (Fin 4) :=
  .pair (.pair (.atom a) (.atom b)) (.atom c)

private theorem sortedTriple (a b c : Fin 4) :
    (chain 2).Sorted (power 3) (triple a b c) :=
  .pair (.pair (.atom trivial) (.atom trivial)) (.atom trivial)

/-- The point (2,2,1) belongs only to face 1. -/
theorem horn₃₂_not_horn₃₁ :
    ¬ Nonempty (Shape.Inclusion theory (horn 3 2) (horn 3 1)) := by
  refine (chain_models 2).not_inclusion (x := triple 2 2 1) ?_ ?_
  · apply (chain_models 2).inclusion (faceInHorn 3 2 1 (by decide))
    refine ⟨sortedTriple 2 2 1, And.intro ?_ ?_⟩
    · exact (show (1 : Fin 4) ≤ 2 ∧ (2 : Fin 4) ≤ 2 by decide)
    · exact Eq.refl _
  · rintro ⟨_, ⟨_, h⟩ | h | ⟨_, h⟩ | ⟨_, h⟩ | h⟩ <;> cases h

/-- The point (2,1,1) belongs only to face 2. -/
theorem horn₃₁_not_horn₃₂ :
    ¬ Nonempty (Shape.Inclusion theory (horn 3 1) (horn 3 2)) := by
  refine (chain_models 2).not_inclusion (x := triple 2 1 1) ?_ ?_
  · apply (chain_models 2).inclusion (faceInHorn 3 1 2 (by decide))
    refine ⟨sortedTriple 2 1 1, And.intro ?_ ?_⟩
    · exact (show (1 : Fin 4) ≤ 1 ∧ (1 : Fin 4) ≤ 2 by decide)
    · exact Eq.refl _
  · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩ | h | ⟨_, h⟩ | h⟩ <;> cases h

end RSTT.Simplicial
