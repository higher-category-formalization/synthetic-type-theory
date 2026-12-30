import Foundation.RSTT.Shape.Basic

/-!
# Finite unions of shapes

An external finite index enumerates the faces of a boundary or horn. Each
union expands to binary disjunctions ending in falsehood. Its introduction
and elimination derivations use only the existing rules for these topes.
-/
namespace RSTT.Shape

variable {S : Signature} {I J : Cube S} {T : Theory S} {m n : Nat}

def unionOf : {m : Nat} → (Fin m → Shape I) → Shape I
  | 0, _ => empty I
  | m+1, A => (A 0).union (unionOf (fun i : Fin m => A i.succ))

@[simp] theorem unionOf_zero (A : Fin 0 → Shape I) :
    unionOf A = empty I := rfl

theorem unionOf_succ (A : Fin (m+1) → Shape I) :
    unionOf A = (A 0).union (unionOf (fun i : Fin m => A i.succ)) := rfl

namespace Inclusion

/-- Include one specified face in the union. -/
def intoUnionOf : {m : Nat} → (A : Fin m → Shape I) → (i : Fin m) →
    Inclusion T (A i) (unionOf A)
  | 0, _, i => Fin.elim0 i
  | m+1, A, i =>
    let rest := fun j : Fin m => A j.succ
    Fin.cases (unionLeft (A 0) (unionOf rest))
      (fun j => (intoUnionOf rest j).trans (unionRight (A 0) (unionOf rest))) i

/-- Prove an inclusion by checking it separately on every face. -/
def fromUnionOf {B : Shape I} : {m : Nat} → {A : Fin m → Shape I} →
    (∀ i, Inclusion T (A i) B) → Inclusion T (unionOf A) B
  | 0, _, _ => ofEmpty B
  | m+1, A, d => fromUnion (d 0)
      (fromUnionOf (A := fun i : Fin m => A i.succ) (fun i => d i.succ))

/-- The face indexing may change, as when a horn omits one of the boundary faces. -/
def reindexUnionOf {A : Fin m → Shape I} {B : Fin n → Shape I}
    (f : Fin m → Fin n) (d : ∀ i, Inclusion T (A i) (B (f i))) :
    Inclusion T (unionOf A) (unionOf B) :=
  fromUnionOf (fun i => (d i).trans (intoUnionOf B (f i)))

def mapUnionOf {A B : Fin m → Shape I} (d : ∀ i, Inclusion T (A i) (B i)) :
    Inclusion T (unionOf A) (unionOf B) :=
  reindexUnionOf id d

end Inclusion

theorem preimage_unionOf (A : Fin m → Shape I)
    {t : Point S 1} (ht : Typed (CubeCtx.single J) t I) :
    (unionOf A).preimage ht = unionOf (fun i => (A i).preimage ht) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change ((A 0).preimage ht).union ((unionOf (fun i : Fin k => A i.succ)).preimage ht) = _
    rw [ih]
    rfl

end RSTT.Shape
