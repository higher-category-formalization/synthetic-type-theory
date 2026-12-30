import Foundation.RSTT.Shape.Union
import Foundation.RSTT.Simplicial.Face

/-!
# Boundaries and horns

Take the union of all faces, omitting face k for Λᵈₖ. An omitted face
contributes ⊥, so the rule for eliminating a horn asks for just the
remaining faces. The definitions extend to dimension zero by an empty
boundary and an empty union for the horn.
-/
namespace RSTT.Simplicial

open Shape

def boundary (d : Nat) : Shape (power d) := unionOf (face d)

def horn (d : Nat) (k : Fin (d+1)) : Shape (power d) :=
  unionOf fun i => if i = k then empty (power d) else face d i

def faceInBoundary (d : Nat) (i : Fin (d+1)) : Inclusion theory (face d i) (boundary d) :=
  .intoUnionOf (face d) i

def boundaryInSimplex (d : Nat) : Inclusion theory (boundary d) (simplex d) :=
  .fromUnionOf (faceInSimplex d)

def faceInHorn (d : Nat) (k i : Fin (d+1)) (hne : i ≠ k) :
    Inclusion theory (face d i) (horn d k) := by
  have a := Inclusion.intoUnionOf (T := theory)
    (fun j => if j = k then empty (power d) else face d j) i
  rw [ite_eq_right hne] at a
  exact a

def fromHorn {d : Nat} {k : Fin (d+1)} {B : Shape (power d)}
    (h : ∀ i, i ≠ k → Inclusion theory (face d i) B) :
    Inclusion theory (horn d k) B := by
  unfold horn
  apply Inclusion.fromUnionOf
  intro i
  split
  · exact .ofEmpty _
  · exact h i (by assumption)

def hornInBoundary (d : Nat) (k : Fin (d+1)) :
    Inclusion theory (horn d k) (boundary d) :=
  fromHorn (fun i _ => faceInBoundary d i)

def hornInSimplex (d : Nat) (k : Fin (d+1)) :
    Inclusion theory (horn d k) (simplex d) :=
  (hornInBoundary d k).trans (boundaryInSimplex d)

/-- Adjoining the missing face recovers the whole boundary. -/
def restoreFace (d : Nat) (k : Fin (d+1)) :
    Same theory ((horn d k).union (face d k)) (boundary d) := by
  refine ⟨.fromUnion (hornInBoundary d k) (faceInBoundary d k),
    .fromUnionOf (A := face d) ?_⟩
  intro i
  by_cases h : i = k
  · subst i
    exact .unionRight _ _
  · exact (faceInHorn d k i h).trans (.unionLeft _ _)

/-- At dimension zero the only equality would identify 0 and 1. -/
def boundaryZero : Same theory (boundary 0) (empty (power 0)) := by
  refine ⟨.fromUnionOf (A := face 0) ?_, .ofEmpty _⟩
  intro i
  cases i using Fin.cases with
  | zero => exact ⟨distinct (.right (.hyp .here (face 0 0).form))⟩
  | succ i => exact Fin.elim0 i

end RSTT.Simplicial
