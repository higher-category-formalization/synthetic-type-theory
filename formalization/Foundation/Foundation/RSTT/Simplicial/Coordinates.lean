import Foundation.RSTT.Simplicial.Face
import Foundation.RSTT.Tope.Congruence

/-!
# Substitution and the coordinate chain

RS v5, §3.2. The adjacent inequalities of 0, t_d, ..., t₁, 1
characterize the simplex at a typed point. The first and last inequalities
follow from the interval laws. The chain is indexed in increasing order,
independently of the numbering of the faces.
-/
namespace RSTT.Simplicial

variable {n m : Nat} {Ξ : CubeCtx sig n} {Φ : TopeCtx sig n}

theorem coords_subst (d : Nat) (t : Point sig n) (i : Fin (d+1)) (σ : PSub sig n m) :
    (coords d t i).subst σ = coords d (t.subst σ) i := by
  match d with
  | 0 => rfl
  | 1 => cases i using Fin.cases <;> rfl
  | d+2 =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact coords_subst (d+1) t.fst j σ

theorem augmented_subst (d : Nat) (t : Point sig n) (i : Fin (d+2)) (σ : PSub sig n m) :
    (augmented d t i).subst σ = augmented d (t.subst σ) i := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact coords_subst d t j σ

theorem faceEq_subst (d : Nat) (i : Fin (d+1)) (t : Point sig n) (σ : PSub sig n m) :
    (faceEq d i t).subst σ = faceEq d i (t.subst σ) := by
  simp only [faceEq, Tope.subst, augmented_subst]

@[simp] theorem face_atPoint (d : Nat) (i : Fin (d+1)) (t : Point sig n) :
    (face d i).atPoint t = .conj (ordered d t) (faceEq d i t) := by
  change Tope.conj ((simplex d).atPoint t)
    ((faceEq d i (.var (0 : Fin 1))).subst (fun _ => t)) = _
  simp only [simplex_atPoint, faceEq_subst, Point.subst]

theorem face_subst (d : Nat) (i : Fin (d+1)) (t : Point sig n) (σ : PSub sig n m) :
    ((face d i).atPoint t).subst σ =
      .conj (ordered d (t.subst σ)) (faceEq d i (t.subst σ)) :=
  ((face d i).atPoint_subst t σ).trans (face_atPoint d i _)

private def coordsLe (d : Nat) (t : Point sig n) (ht : Typed Ξ t (power d))
    (h : Deriv theory Ξ Φ (ordered d t)) (i : Fin d) :
    Deriv theory Ξ Φ (le (coords d t i.castSucc) (coords d t i.succ)) := by
  match d with
  | 0 => exact Fin.elim0 i
  | 1 =>
    cases i using Fin.cases with
    | zero => exact upper ht
    | succ j => exact Fin.elim0 j
  | 2 =>
    cases i using Fin.cases with
    | zero => exact h
    | succ j => exact coordsLe 1 t.fst (.fst ht) .truth j
  | d+3 =>
    cases i using Fin.cases with
    | zero => exact .left h
    | succ j => exact coordsLe (d+2) t.fst (.fst ht) (.right h) j

/-- Read any adjacent inequality, including the two endpoint bounds. -/
def simplexAdjacent (d : Nat) {t : Point sig n} (ht : Typed Ξ t (power d))
    (h : Deriv theory Ξ Φ ((simplex d).atPoint t)) (i : Fin (d+1)) :
    Deriv theory Ξ Φ (le (augmented d t i.castSucc) (augmented d t i.succ)) := by
  rw [simplex_atPoint] at h
  cases i using Fin.cases with
  | zero => exact lower (coords_typed d ht 0)
  | succ j => exact coordsLe d t ht h j

private def orderedOfCoords (d : Nat) (t : Point sig n)
    (h : ∀ i : Fin d, Deriv theory Ξ Φ (le (coords d t i.castSucc) (coords d t i.succ))) :
    Deriv theory Ξ Φ (ordered d t) := by
  match d with
  | 0 | 1 => exact .truth
  | 2 => exact h 0
  | d+3 => exact .conj (h 0) (orderedOfCoords (d+2) t.fst (fun i => h i.succ))

/-- Recover the simplex predicate by retaining only the internal comparisons. -/
def simplexOfAdjacent (d : Nat) (t : Point sig n)
    (h : ∀ i : Fin (d+1),
      Deriv theory Ξ Φ (le (augmented d t i.castSucc) (augmented d t i.succ))) :
    Deriv theory Ξ Φ ((simplex d).atPoint t) := by
  rw [simplex_atPoint]
  exact orderedOfCoords d t (fun i => h i.succ)

end RSTT.Simplicial
