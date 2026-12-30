import Foundation.RSTT.Models.Chain
import Foundation.RSTT.Models.Shapes
import Foundation.RSTT.Simplicial.Coordinates

/-!
# Coordinates of simplices in finite chains

A weakly increasing sequence with fixed endpoints determines a point of
the simplex. Its equal adjacent entries determine exactly which faces contain it.
-/
namespace RSTT.Simplicial.Chain

open Interpretation

variable {m n : Nat}

/-- Store the interior entries of 0, t_d, ..., t₁, 1 as a left-associated
tuple in the order t₁, ..., t_d. The endpoints do not occupy any factors. -/
def tuple : {d : Nat} → (Fin (d+2) → Fin (m+2)) → Val (Fin (m+2))
  | 0, _ => .unit
  | 1, w => .atom (w 1)
  | d+2, w => .pair (tuple (d := d+1) (fun i => w i.succ)) (.atom (w (Fin.succ 0)))

theorem tuple_sorted {d : Nat} (w : Fin (d+2) → Fin (m+2)) :
    (chain m).Sorted (power d) (tuple w) := by
  match d with
  | 0 => exact .unit
  | 1 => exact .atom trivial
  | d+2 => exact .pair (tuple_sorted (d := d+1) (fun i => w i.succ)) (.atom trivial)

-- Dropping the first entry preserves the upper endpoint only.
private theorem eval_coords {d : Nat} (w : Fin (d+2) → Fin (m+2))
    (hi : w (Fin.last (d+1)) = Fin.last (m+1))
    {ρ : (chain m).Env n} {t : Point sig n} (e : (chain m).eval ρ t = tuple w)
    (i : Fin (d+1)) : (chain m).eval ρ (coords d t i) = .atom (w i.succ) := by
  match d with
  | 0 =>
    cases i using Fin.cases with
    | zero => exact congrArg Val.atom hi.symm
    | succ j => exact Fin.elim0 j
  | 1 =>
    cases i using Fin.cases with
    | zero => exact e
    | succ j =>
      cases j using Fin.cases with
      | zero => exact congrArg Val.atom hi.symm
      | succ k => exact Fin.elim0 k
  | d+2 =>
    cases i using Fin.cases with
    | zero => exact congrArg Val.snd e
    | succ j =>
      exact eval_coords (d := d+1) (fun k => w k.succ) hi
        (ρ := ρ) (t := t.fst) (congrArg Val.fst e) j

private theorem ordered_of_tests {d : Nat} {ρ : (chain m).Env n} (t : Point sig n)
    (h : ∀ i : Fin d, (chain m).test ρ (le (coords d t i.castSucc) (coords d t i.succ))) :
    (chain m).test ρ (ordered d t) := by
  match d with
  | 0 | 1 => exact True.intro
  | 2 => exact h 0
  | d+3 => exact ⟨h 0, ordered_of_tests (d := d+2) (ρ := ρ) t.fst (fun i => h i.succ)⟩

variable {d : Nat} (w : Fin (d+2) → Fin (m+2))
  (lo : w 0 = 0) (hi : w (Fin.last (d+1)) = Fin.last (m+1))
  (mono : ∀ i : Fin (d+1), w i.castSucc ≤ w i.succ)

include lo hi in
theorem eval_augmented (i : Fin (d+2)) :
    (chain m).eval (fun _ => tuple w) (augmented d (.var (0 : Fin 1)) i) = .atom (w i) := by
  cases i using Fin.cases with
  | zero => exact congrArg Val.atom lo.symm
  | succ j => exact eval_coords w hi (ρ := fun _ : Fin 1 => tuple w) (t := .var 0) rfl j

include lo hi mono

theorem tuple_simplex : (chain m).Contains (simplex d) (tuple w) := by
  let ρ : (chain m).Env 1 := fun _ => tuple w
  let t : Point sig 1 := .var 0
  have adj (i : Fin (d+1)) :
      (chain m).test ρ (le (augmented d t i.castSucc) (augmented d t i.succ)) := by
    simp only [test, ρ, t, eval_augmented w lo hi]
    exact mono i
  exact ⟨tuple_sorted w, ordered_of_tests (d := d) (ρ := ρ) t (fun i => adj i.succ)⟩

theorem tuple_face (i : Fin (d+1)) :
    (chain m).Contains (face d i) (tuple w) ↔ w i.rev.castSucc = w i.rev.succ := by
  have eq : (chain m).test (fun _ => tuple w) (faceEq d i (.var (0 : Fin 1))) ↔
      w i.rev.castSucc = w i.rev.succ := by
    simp only [faceEq, test, eval_augmented w lo hi]
    exact ⟨Val.atom.inj, congrArg Val.atom⟩
  have h := tuple_simplex w lo hi mono
  exact ⟨fun a => eq.mp a.2.2, fun b => ⟨h.1, h.2, eq.mpr b⟩⟩

end RSTT.Simplicial.Chain
