import TriangulatedModel.PushoutComponents

/-!
# Substitution of a double mapping cylinder

Base change of a raw cylinder is canonically isomorphic to the
raw cylinder of the pulled-back span. We compute the maps on
each of the three pieces.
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


namespace HomotopyPushout
open Universe Universe.Split
variable {B : Cubes.{u}} {A X Y Z : Over B}

namespace Substitution
variable (K : Over B) (f : A ⟶ X) (g : A ⟶ Y)

abbrev arg (A : Over B) := Over.mk (first K A)
abbrev arrow (f : A ⟶ X) : arg K A ⟶ arg K X :=
  Over.homMk (sub K f) (act_first f K)

abbrev changed := rawSum (arrow K f) (arrow K g)
abbrev l := left (arrow K f) (arrow K g)
abbrev r := right (arrow K f) (arrow K g)
abbrev j := joint (arrow K f) (arrow K g)

theorem unique {T : Cubes.{u}} {u v : (changed K f g).left ⟶ T}
    (a : (l K f g).left ≫ u = (l K f g).left ≫ v)
    (b : (r K f g).left ≫ u = (r K f g).left ≫ v)
    (c : (j K f g).left ≫ u = (j K f g).left ≫ v) : u = v := by
  let F := Over.forget K.left
  apply (F.map_isPushout (second_square (arrow K f) (arrow K g))).hom_ext _ b
  apply (F.map_isPushout (first_square (arrow K f))).hom_ext
  · exact ((Category.assoc _ _ _).symm.trans c).trans (Category.assoc _ _ _)
  · exact ((Category.assoc _ _ _).symm.trans a).trans (Category.assoc _ _ _)

abbrev target := arg K (rawSum f g)

def part : cyl (arg K A) ⟶ target K f g :=
  Over.homMk (tube f g K) (by
    have t : (unfoldCyl K A).hom ≫ first K (cyl A) =
        CartesianMonoidalCategory.snd _ _ ≫ first K A := by
      have u : sub K (away weight A) ≫ first K A = first K (cyl A) := act_first _ _
      exact (congrArg ((unfoldCyl K A).hom ≫ ·) u.symm).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ first K A) (cyl_away K A)))
    change _ ≫ first K (rawSum f g) = _
    rw [tube,Category.assoc,act_first]
    exact t)

def firstMap : half (arrow K f) ⟶ target K f g :=
  pushout.desc (part K f g) (arrow K (left f g)) (Over.OverMorphism.ext (tube_start f g K))

theorem first_part :
    initialPart (arrow K f) ≫ firstMap K f g = part K f g := pushout.inl_desc _ _ _
theorem first_left :
    firstLeg (arrow K f) ≫ firstMap K f g = arrow K (left f g) := pushout.inr_desc _ _ _

def toChangedBase : changed K f g ⟶ target K f g :=
  pushout.desc (firstMap K f g) (arrow K (right f g)) (by
    rw [remaining,Category.assoc,first_part]
    exact Over.OverMorphism.ext (tube_finish f g K))

theorem include_part :
    includeHalf (arrow K f) (arrow K g) ≫ toChangedBase K f g = firstMap K f g :=
  pushout.inl_desc _ _ _

theorem to_left : l K f g ≫ toChangedBase K f g = arrow K (left f g) := by
  rw [l,left,Category.assoc,include_part,first_left]

theorem to_right : r K f g ≫ toChangedBase K f g = arrow K (right f g) :=
  pushout.inr_desc _ _ _

theorem to_path : j K f g ≫ toChangedBase K f g = part K f g := by
  rw [j,joint,Category.assoc,include_part,first_part]

theorem left_value : (l K f g).left ≫ (toChangedBase K f g).left = sub K (left f g) :=
  congrArg (fun t => Over.Hom.left t) (to_left K f g)

theorem right_value : (r K f g).left ≫ (toChangedBase K f g).left = sub K (right f g) :=
  congrArg (fun t => Over.Hom.left t) (to_right K f g)

theorem path_value : (j K f g).left ≫ (toChangedBase K f g).left = tube f g K :=
  congrArg (fun t => Over.Hom.left t) (to_path K f g)

instance cylinder_iso : IsIso (toChangedBase K f g).left := by
  obtain ⟨v,a,b,c⟩ := triples f g K (l K f g).left (r K f g).left (j K f g).left
    (congrArg (fun t => Over.Hom.left t) (start (arrow K f) (arrow K g)))
    (congrArg (fun t => Over.Hom.left t) (finish (arrow K f) (arrow K g)))
  refine ⟨v,unique K f g ?_ ?_ ?_,triples_ext f g K ?_ ?_ ?_⟩
  · rw [← Category.assoc,left_value,a,Category.comp_id]
  · rw [← Category.assoc,right_value,b,Category.comp_id]
  · rw [← Category.assoc,path_value,c,Category.comp_id]
  · rw [← Category.assoc,a,left_value]
    exact (Category.comp_id _).symm
  · rw [← Category.assoc,b,right_value]
    exact (Category.comp_id _).symm
  · rw [← Category.assoc,c,path_value]
    exact (Category.comp_id _).symm

end Substitution
end HomotopyPushout
end RSTT.Triangulated
