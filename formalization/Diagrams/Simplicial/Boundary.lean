import Simplicial.Simplex

/-!
# Faces, boundaries and horns as simplicial subsets

Each comparison remembers both vertical isomorphisms and the commuting
square. The small horn of RS 5.5 uses the exact inclusion from Foundation.
-/
namespace RSTT.Simplicial.Transfer
open RSTT.Interpretation

universe u v u' v'
variable {m n d : Nat}

structure Square {A : Space.{u}} {B : Space.{v}} {C : Space.{u'}} {D : Space.{v'}}
    (i : Map A B) (j : Map C D) where
  source : Iso A C
  target : Iso B D
  comm : ∀ {n} (x : A.level n), target.toMap.app (i.app x) = j.app (source.toMap.app x)

namespace Faces

variable (U : Fin (d+1) → Prop)

/-- Union of those codimension-one faces whose indices satisfy U. -/
def In (a : Arrow n d) : Prop := ∃ k, U k ∧ ∀ i, a i ≠ k

def subset : Space where
  level n := {a : Arrow n d // In U a}
  pull f x := ⟨x.val.comp f, by
    obtain ⟨k,p,h⟩ := x.property
    exact ⟨k, p, fun i => h (f i)⟩⟩
  id _ := rfl
  comp _ _ _ := rfl

def into : Map (subset U) (standard d) := ⟨fun x => x.val, fun _ _ => rfl⟩

open Simplex
variable {D : Shape (power d)}

structure Match (D : Shape (power d)) where
  incl : Shape.Inclusion theory D (simplex d)
  test : ∀ {n} (a : Arrow n d), (chain n).Contains D (encode a).val ↔ In U a

namespace Match

variable {U} (h : Match U D)
include h

def forget (x : (shape D).level n) : PointOf d n :=
  ⟨x.val, (chain_models n).inclusion h.incl x.property⟩

def comparison : Iso (subset U) (shape D) where
  toMap := {
    app := fun x => ⟨(encode x.val).val, (h.test x.val).mpr x.property⟩
    nat := fun f x => Subtype.ext (congrArg (fun p : PointOf d _ => p.val) (encode_nat x.val f)) }
  inv := {
    app := fun x => ⟨decode (h.forget x), (h.test _).mp (by rw [encode_decode]; exact x.property)⟩
    nat := fun f x => Subtype.ext (decode_nat (h.forget x) f) }
  left x := Subtype.ext (decode_encode x.val)
  right x := Subtype.ext (congrArg (fun p : PointOf d _ => p.val) (encode_decode (h.forget x)))

def square : Square (into U) (inclusion h.incl) :=
  ⟨h.comparison, Simplex.iso _, fun _ => rfl⟩

end Match

theorem face_test (a : Arrow n d) (j : Fin (d+1)) :
    (chain n).Contains (face d j) (encode a).val ↔ ∀ i, a i ≠ j :=
  (Chain.tuple_face _ (Table.write_zero a) (Table.write_last a) (Table.write_mono a) j).trans
    (Table.omit_iff a j)

def single (k : Fin (d+1)) : Match (fun i => i = k) (face d k) where
  incl := faceInSimplex d k
  test a := by simp only [In, face_test]; simp

def all (d : Nat) : Match (fun _ => True) (boundary d) where
  incl := boundaryInSimplex d
  test a := by simp only [In, contains_boundary, face_test, true_and]

def except (k : Fin (d+1)) : Match (fun i => i ≠ k) (horn d k) where
  incl := hornInSimplex d k
  test a := by simp only [In, contains_horn, face_test]

def same {U : Fin (d+1) → Prop} {E : Shape (power d)} (h : Match U D)
    (s : Shape.Same theory E D) (i : Shape.Inclusion theory E (simplex d)) : Match U E where
  incl := i
  test {n} a := ((chain_models n).same s).trans (h.test a)

def inner : Match (fun i : Fin 3 => i ≠ 1) horn₂₁ :=
  same (except (d := 2) 1) horn₂₁Same horn₂₁InSimplex

def rim : Match (fun _ : Fin 3 => True) boundary₂ :=
  same (all 2) boundary₂Same boundary₂InSimplex

def endpoints : Match (fun _ : Fin 2 => True) boundary₁ :=
  same (all 1) boundary₁Same (boundary₁Same.forward.trans (boundaryInSimplex 1))

end Faces

abbrev innerHorn := Faces.subset (fun i : Fin 3 => i ≠ 1)
abbrev innerIncl := Faces.into (fun i : Fin 3 => i ≠ 1)

/-- The inclusion in RS 5.5. -/
def hornSquare : Square innerIncl (inclusion horn₂₁InSimplex) := Faces.inner.square

theorem missing : ¬ (chain 2).Contains horn₂₁ (Simplex.encode (.id 2)).val := by
  intro h
  obtain ⟨i, _, e⟩ := (Faces.inner.test _).mp h
  exact e i rfl

end RSTT.Simplicial.Transfer
