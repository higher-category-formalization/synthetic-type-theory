import TriangulatedModel.CylinderChange

/-!
# The double cylinder represents compatible triples

The representing property holds at every base parameter. The
middle component has the genuine interval as its first factor.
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


open MonoidalCategory

variable (f : A ⟶ X) (g : A ⟶ Y) (K : Over B)

abbrev tube := (unfoldCyl K A).hom ≫ sub K (joint f g)

theorem tube_start :
    endPoint false _ ≫ tube f g K = sub K f ≫ sub K (left f g) := by
  rw [tube,← Category.assoc,cylinder_end,← sub_comp,start,sub_comp]

theorem tube_finish :
    endPoint true _ ≫ tube f g K = sub K g ≫ sub K (right f g) := by
  rw [tube,← Category.assoc,cylinder_end,← sub_comp,finish,sub_comp]

theorem tube_second :
    tube f g K ≫ second K (rawSum f g) = weight ◁ second K A ≫ (joint f g).left := by
  rw [tube,Category.assoc,act_second,← Category.assoc,cyl_image]

variable {D : Cubes.{u}}

theorem triples_ext {m n : pullback K.hom (rawSum f g).hom ⟶ D}
    (l : sub K (left f g) ≫ m = sub K (left f g) ≫ n)
    (r : sub K (right f g) ≫ m = sub K (right f g) ≫ n)
    (h : tube f g K ≫ m = tube f g K ≫ n) : m = n := by
  apply (sub_pushout K (second_square f g)).hom_ext _ r
  apply (sub_pushout K (first_square f)).hom_ext
  · apply (cancel_epi (unfoldCyl K A).hom).mp
    rw [tube,joint,sub_comp,Category.assoc,Category.assoc,Category.assoc,
      Category.assoc] at h
    exact h
  · rw [left,sub_comp,Category.assoc,Category.assoc] at l
    exact l

theorem triples (a : pullback K.hom X.hom ⟶ D) (b : pullback K.hom Y.hom ⟶ D)
    (c : weight ⊗ pullback K.hom A.hom ⟶ D)
    (l : endPoint false _ ≫ c = sub K f ≫ a)
    (r : endPoint true _ ≫ c = sub K g ≫ b) :
    ∃ m : pullback K.hom (rawSum f g).hom ⟶ D,
      sub K (left f g) ≫ m = a ∧ sub K (right f g) ≫ m = b ∧ tube f g K ≫ m = c := by
  let d := (unfoldCyl K A).inv ≫ c
  have e (v : Bool) : sub K (enter A v) ≫ d = endPoint v _ ≫ c := by
    unfold d
    rw [← cylinder_end,Category.assoc,Iso.hom_inv_id_assoc]
  let s := sub_pushout K (first_square f)
  let t := sub_pushout K (second_square f g)
  let m := s.desc d a ((e false).trans l)
  have u : sub K (initialPart f) ≫ m = d := s.inl_desc _ _ _
  have v : sub K (firstLeg f) ≫ m = a := s.inr_desc _ _ _
  have w : sub K (remaining f) ≫ m = sub K g ≫ b := by
    rw [remaining,sub_comp,Category.assoc,u,e,r]
  let n := t.desc m b w
  have j : sub K (includeHalf f g) ≫ n = m := t.inl_desc _ _ _
  refine ⟨n,?_,t.inr_desc _ _ _,?_⟩
  · rw [left,sub_comp,Category.assoc,j,v]
  · rw [tube,joint,sub_comp,Category.assoc,Category.assoc,j,u]
    exact (unfoldCyl K A).hom_inv_id_assoc _

end HomotopyPushout
end RSTT.Triangulated
