import Foundation.RSTT.Models.Chain
import Foundation.RSTT.Models.Shapes
import Foundation.RSTT.Simplicial.LowDim

/-!
# Strict inclusions in dimensions one and two

The coordinates below are ranks in a finite chain. Its maximal rank
interprets the upper endpoint. In dimension two we write the pair in
the order (s,t), so the simplex condition is t ≤ s.
-/

namespace RSTT.Simplicial

/-- A point strictly between the endpoints lies outside the boundary. -/
theorem simplex₁_not_boundary₁ :
    ¬ Nonempty (Shape.Inclusion theory (simplex 1) boundary₁) := by
  refine (chain_models 1).not_inclusion (x := .atom (1 : Fin 3))
    ⟨.atom trivial, True.intro⟩ ?_
  rintro ⟨_, h | h⟩ <;> cases h

/-- The opposite corner violates the order of the coordinates. -/
theorem square_not_simplex₂ :
    ¬ Nonempty (Shape.Inclusion theory (.full (power 2)) (simplex 2)) := by
  refine (chain_models 0).not_inclusion (x := .pair (.atom (0 : Fin 2)) (.atom (1 : Fin 2)))
    ⟨.pair (.atom trivial) (.atom trivial), True.intro⟩ ?_
  exact fun h => (show ¬ (1 : Fin 2) ≤ 0 by decide) h.2

/-- At (2,1) in the four-element chain, all three inequalities are strict. -/
theorem simplex₂_not_boundary₂ :
    ¬ Nonempty (Shape.Inclusion theory (simplex 2) boundary₂) := by
  refine (chain_models 2).not_inclusion (x := .pair (.atom (2 : Fin 4)) (.atom (1 : Fin 4)))
    ⟨.pair (.atom trivial) (.atom trivial), ?_⟩ ?_
  · exact (show (1 : Fin 4) ≤ 2 by decide)
  rintro ⟨_, ⟨h, _⟩ | h | ⟨_, h⟩⟩ <;> cases h

/-- The middle point of the diagonal is on the missing face of the inner horn. -/
theorem boundary₂_not_horn₂₁ :
    ¬ Nonempty (Shape.Inclusion theory boundary₂ horn₂₁) := by
  refine (chain_models 1).not_inclusion (x := .pair (.atom (1 : Fin 3)) (.atom (1 : Fin 3)))
    ⟨.pair (.atom trivial) (.atom trivial), ?_⟩ ?_
  · exact Or.inr (Or.inl rfl)
  rintro ⟨_, h | h⟩ <;> cases h

end RSTT.Simplicial
