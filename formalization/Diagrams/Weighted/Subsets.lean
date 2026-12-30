import Weighted.Pasting

/-!
# The horizontal and vertical generators

A horizontal subobject can be arbitrary. Deciding membership is
only required for boundaries of representables, in either direction.
-/
namespace RSTT.Simplicial.Transfer.Weighted
open Double
universe u v w

structure Part (A : Space.{u}) where
  test : ∀ {m}, A.level m → Prop
  stable : ∀ {l m} (f : Arrow l m) {x : A.level m}, test x → test (A.pull f x)

variable {A : Space.{u}} {B : Space.{v}} {m n k l : Nat}

def times (A : Space.{u}) (B : Space.{v}) : Space where
  level i := A.level i × B.level i
  pull f x := (A.pull f x.1, B.pull f x.2)
  id x := Prod.ext (A.id x.1) (B.id x.2)
  comp f g x := Prod.ext (A.comp f g x.1) (B.comp f g x.2)

namespace Part

def obj (P : Part A) : Space where
  level i := {z : A.level i // P.test z}
  pull f z := ⟨A.pull f z.val, P.stable f z.property⟩
  id z := Subtype.ext (A.id z.val)
  comp f g z := Subtype.ext (A.comp f g z.val)

def into (P : Part A) : Map P.obj A := ⟨fun x => x.val, fun _ _ => rfl⟩

/-- Union of the two faces in the cartesian pushout product. -/
def cross (P : Part A) (Q : Part B) : Part (times A B) where
  test z := P.test z.1 ∨ Q.test z.2
  stable {_ _} f {_} h := Or.imp (P.stable f) (Q.stable f) h

end Part

def rim (m : Nat) : Part (standard m) :=
  ⟨fun a => misses a, fun {_ _} f {_} h => misses_comp h f⟩

def hornPart {m : Nat} (j : Fin (m+1)) : Part (standard m) where
  test a := Faces.In (fun i => i ≠ j) a
  stable {_ _} f {_} h := by
    obtain ⟨k,p,l⟩ := h
    exact ⟨k,p,fun i => l (f i)⟩

abbrev inner := hornPart (m := 2) 1
abbrev generator (m : Nat) := ((rim m).cross inner).into

theorem rim_iff (a : Arrow k m) :
    (rim m).test a ↔ Faces.In (fun _ => True) a := by
  simp only [rim, misses, Faces.In, true_and]

instance decideMisses (a : Arrow k m) : Decidable (misses a) := by
  unfold misses
  infer_instance

def BoundaryTest (f : Map A B) := ∀ n, HasLift (rim n).into f

def repack (m n : Nat) (A : Space.{u}) :
    Equiv (prod (rectangle m n) (horiz A)) (box (times (standard m) A) (standard n)) where
  hom := ⟨fun z => ((z.1.1,z.2),z.1.2), fun _ _ _ => rfl⟩
  inv := ⟨fun z => ((z.1.1,z.2),z.1.2), fun _ _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

end RSTT.Simplicial.Transfer.Weighted
