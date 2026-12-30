import Foundation.RSTT.Simplicial.Simplex

/-!
# Codimension-one faces

Index 0 sets the first coordinate to 1, and index d sets the last
coordinate to 0. An internal face identifies adjacent coordinates.
The ordering part remains explicit in each face. Its redundancy in
some low-dimensional formulas requires a derivation.
-/
namespace RSTT.Simplicial

variable {n : Nat} {Ξ : CubeCtx sig n}

/-- Coordinates in increasing order followed by 1. -/
def coords : (d : Nat) → Point sig n → Fin (d+1) → Point sig n
  | 0, _ => fun _ => one
  | 1, t => Fin.cases t (fun _ => one)
  | d+2, t => Fin.cases t.snd (coords (d+1) t.fst)

theorem coords_typed (d : Nat) {t : Point sig n} (ht : Typed Ξ t (power d))
    (i : Fin (d+1)) : Typed Ξ (coords d t i) interval := by
  match d with
  | 0 => exact typedOne
  | 1 =>
    cases i using Fin.cases with
    | zero => exact ht
    | succ => exact typedOne
  | d+2 =>
    cases i using Fin.cases with
    | zero => exact .snd ht
    | succ i => exact coords_typed (d+1) (.fst ht) i

/-- Include the lower endpoint. The sequence is 0, t_d, ..., t₁, 1. -/
def augmented (d : Nat) (t : Point sig n) : Fin (d+2) → Point sig n :=
  Fin.cases zero (coords d t)

theorem augmented_typed (d : Nat) {t : Point sig n} (ht : Typed Ξ t (power d))
    (i : Fin (d+2)) : Typed Ξ (augmented d t i) interval := by
  cases i using Fin.cases with
  | zero => exact typedZero
  | succ i => exact coords_typed d ht i

def faceEq (d : Nat) (i : Fin (d+1)) (t : Point sig n) : Tope sig n :=
  .eq (augmented d t i.rev.castSucc) (augmented d t i.rev.succ)

theorem faceEq_form (d : Nat) (i : Fin (d+1)) {t : Point sig n} (ht : Typed Ξ t (power d)) :
    Form Ξ (faceEq d i t) :=
  .eq (augmented_typed d ht _) (augmented_typed d ht _)

def face (d : Nat) (i : Fin (d+1)) : Shape (power d) :=
  (simplex d).inter ⟨faceEq d i (.var 0), faceEq_form d i (.var 0)⟩

def faceInSimplex (d : Nat) (i : Fin (d+1)) :
    Shape.Inclusion theory (face d i) (simplex d) :=
  .interLeft _ _

end RSTT.Simplicial
