import Weighted.Subsets

/-!
# A vertical boundary paired with an arbitrary horizontal subobject

This presentation will also apply to inner horns. For the horizontal
boundary it gives exactly the rectangle test.
-/
namespace RSTT.Simplicial.Transfer.Weighted
open Double
universe u v
variable {A : Space.{u}} (P : Part A) (n : Nat)

namespace Side

def obj : Double where
  level k l := {z : A.level k × Arrow l n // P.test z.1 ∨ misses z.2}
  pull a b z := ⟨(A.pull a z.val.1,z.val.2.comp b),
    Or.imp (P.stable a) (fun h => misses_comp h b) z.property⟩
  id z := Subtype.ext (Prod.ext (A.id z.val.1) rfl)
  comp a _ c _ z := Subtype.ext (Prod.ext (A.comp a c z.val.1) rfl)

def into : Hom (obj P n) (box A (standard n)) := ⟨fun z => z.val, fun _ _ _ => rfl⟩

def left : Hom (box A (rim n).obj) (obj P n) :=
  ⟨fun z => ⟨(z.1,z.2.val), Or.inr z.2.property⟩, fun _ _ _ => rfl⟩

def right : Hom (box P.obj (standard n)) (obj P n) :=
  ⟨fun z => ⟨(z.1.val,z.2), Or.inl z.1.property⟩, fun _ _ _ => rfl⟩

def cover : Cover (external P.into (idMap (rim n).obj))
    (external (idMap P.obj) (rim n).into) (left P n) (right P n) where
  agree := rfl
  left a b h := by
    have e := congrArg Subtype.val h
    exact Prod.ext (congrArg (fun z => z.1) e) (Subtype.ext (congrArg (fun z => z.2) e))
  right a b h := by
    have e := congrArg Subtype.val h
    exact Prod.ext (Subtype.ext (congrArg (fun z => z.1) e)) (congrArg (fun z => z.2) e)
  meet a b h := by
    have e := congrArg Subtype.val h
    exact ⟨(b.1,a.2),Prod.ext (congrArg (fun z => z.1) e).symm rfl,
      Prod.ext rfl (congrArg (fun z => z.2) e)⟩
  split z := by
    by_cases h : misses z.val.2
    · exact .inl ⟨(z.val.1,⟨z.val.2,h⟩),rfl⟩
    · exact .inr ⟨(⟨z.val.1,z.property.resolve_right h⟩,z.val.2),rfl⟩

theorem test (X : Double.{v}) :
    HasLift (rim n).into (restriction P.into X) ↔ Fills (into P n) X :=
  (box_lift _ _ _).trans ((cover P n).fills (into P n) X).symm

end Side
end RSTT.Simplicial.Transfer.Weighted
