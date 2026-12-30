import TriangulatedModel.SimplexReading
import TriangulatedModel.PhoaChange

/-!
# The nested simplex over an arbitrary context

The family is stable under substitution. Its total space
is the product of the context with the represented simplex.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


namespace Context.A2.Clipped
open RSTT.Triangulated.Simplicial


def bounded : (n : ℕ) → {X : Cubes.{u}} → (X ⟶ interval) → Family X
| 0, X, _ => doneAt X
| n+1, X, b => layer b (bounded n (topVar X))

def reads : (n : ℕ) → {X : Cubes.{u}} → (b : X ⟶ interval) → Reads n b (bounded n b)
| 0, _, b => emptyReads b
| n+1, X, b => nextReads b (reads n (topVar X))

abbrev shape (n : ℕ) (X : Cubes.{u}) := bounded n (hi X)
abbrev rank (n : ℕ) (X : Cubes.{u}) : (shape n X).total ⟶ chain n := (reads n (hi X)).rank

theorem small (n : ℕ) {X : Cubes.{u+1}} (b : X ⟶ interval) : (bounded n b).d.Bounded := by
  induction n generalizing X with
  | zero => exact A2.small.identity
  | succ n ih => exact A2.small.sigma ((ih (topVar X)).sigma A2.small.identity)

variable {X Y : Cubes.{u}} (n : ℕ) (b : X ⟶ interval) (p : Y ⟶ X)

theorem pull : bounded n (p ≫ b) = (bounded n b).pull p := by
  induction n generalizing X Y with
  | zero => exact id_pull (lo X) (lo X) p
  | succ n ih =>
    rw [bounded,bounded,layer,layer,comparison_pull,comparison_pull]
    apply (Restriction.step_along p).sigma
    apply Phoa.const_pull
    · rw [← Restriction.step_coord p,ih]
    · rw [← Restriction.step_coord p,← Restriction.step_proj_assoc,le_pull]

theorem shape_pull : shape n Y = (shape n X).pull p :=
  pull n (hi X) p

theorem rank_square (X : Cubes.{u}) :
    IsPullback (rank n X) (shape n X).projection (terminal.from (chain n)) (terminal.from X) := by
  refine IsPullback.mk' (terminalIsTerminal.hom_ext _ _) ?_ ?_
  · intro T a b e w
    exact (reads n (hi X)).unique e w
  · intro T t f _
    exact (reads n (hi X)).existsAt f t ((order _ _).mp ⟨proof _ _ (leTop _)⟩)

abbrev closed (n : ℕ) := (shape n (⊤_ Cubes.{u})).total

def identify (n : ℕ) : closed.{u} n ≅ Flat.simplex n :=
  let _ : IsIso (terminal.from (⊤_ Cubes.{u})) :=
    isIso_of_isTerminal terminalIsTerminal terminalIsTerminal _
  let _ : IsIso (rank n (⊤_ Cubes.{u})) := (rank_square n _).isIso_fst_of_isIso
  asIso (rank n _)

end Context.A2.Clipped
end RSTT.Triangulated
