import Foundation.RSTT.Models.Shapes
import Foundation.RSTT.Simplicial.Boundary

/-!
# Membership in finite unions, boundaries and horns

These equivalences use only the interpretation of disjunction and
falsehood. They apply before checking the laws of an interval theory.
-/

namespace RSTT.Interpretation

variable {S : Signature} {I : Cube S} {M : Interpretation S} {y : Val M.Carrier}

theorem contains_union {A B : Shape I} :
    M.Contains (A.union B) y ↔ M.Contains A y ∨ M.Contains B y := by
  constructor
  · rintro ⟨hy, h | h⟩
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr ⟨hy, h⟩
  · rintro (⟨hy, h⟩ | ⟨hy, h⟩)
    · exact ⟨hy, Or.inl h⟩
    · exact ⟨hy, Or.inr h⟩

theorem contains_unionOf {m : Nat} {A : Fin m → Shape I} :
    M.Contains (Shape.unionOf A) y ↔ ∃ i, M.Contains (A i) y := by
  induction m with
  | zero =>
    exact ⟨fun h => False.elim h.2, fun ⟨i, _⟩ => Fin.elim0 i⟩
  | succ m ih =>
    rw [Shape.unionOf_succ, contains_union, ih]
    constructor
    · rintro (h | ⟨i, h⟩)
      · exact ⟨0, h⟩
      · exact ⟨i.succ, h⟩
    · rintro ⟨i, h⟩
      cases i using Fin.cases with
      | zero => exact Or.inl h
      | succ j => exact Or.inr ⟨j, h⟩

end RSTT.Interpretation

namespace RSTT.Simplicial

variable {M : Interpretation sig} {d : Nat} {k : Fin (d+1)} {x : Interpretation.Val M.Carrier}

theorem contains_boundary :
    M.Contains (boundary d) x ↔ ∃ i, M.Contains (face d i) x :=
  Interpretation.contains_unionOf

theorem contains_horn :
    M.Contains (horn d k) x ↔ ∃ i, i ≠ k ∧ M.Contains (face d i) x := by
  rw [horn, Interpretation.contains_unionOf]
  constructor
  · rintro ⟨i, h⟩
    by_cases e : i = k
    · simp only [ite_eq_left e] at h
      exact False.elim h.2
    · exact ⟨i, e, by simpa only [ite_eq_right e] using h⟩
  · rintro ⟨i, e, h⟩
    exact ⟨i, by simpa only [ite_eq_right e] using h⟩

end RSTT.Simplicial
