import TriangulatedModel.AcyclicRestriction

/-!
# Cylinders after arbitrary change of parameter

Base change in the slice preserves both pushouts. It identifies the
cylinder of the changed span with the changed cylinder and carries
each endpoint to the corresponding endpoint.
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

variable (K : Over B)

abbrev sub (i : A ⟶ X) := ((act i).app K).left

theorem sub_comp (f : A ⟶ X) (g : X ⟶ Y) :
    sub K (f ≫ g) = sub K f ≫ sub K g := by
  apply pullback.hom_ext
  · rw [Category.assoc,act_first,act_first,act_first]
  · rw [Category.assoc,act_second,act_second,← Category.assoc (sub K f),act_second,Category.assoc]
    rfl

theorem sub_pushout {a : A ⟶ X} {b : A ⟶ Y} {c : X ⟶ Z} {d : Y ⟶ Z}
    (s : IsPushout a b c d) :
    IsPushout (sub K a) (sub K b) (sub K c) (sub K d) :=
  (pulled s K).of_iso (pullbackSymmetry _ _) (pullbackSymmetry _ _)
    (pullbackSymmetry _ _) (pullbackSymmetry _ _)
    (exchange a K) (exchange b K) (exchange c K) (exchange d K)

variable (A : Over B)

def unfoldCyl : weight ⊗ pullback K.hom A.hom ≅ pullback K.hom (cyl A).hom :=
  (square weight (second K A)).isoPullback ≪≫ (act_square (away weight A) K).isoPullback.symm

theorem cyl_image :
    (unfoldCyl K A).hom ≫ second K (cyl A) = weight ◁ second K A := by
  rw [unfoldCyl,Iso.trans_hom,Iso.symm_hom,Category.assoc,
    (act_square (away weight A) K).isoPullback_inv_fst]
  exact (square _ _).isoPullback_hom_fst

theorem cyl_away :
    (unfoldCyl K A).hom ≫ sub K (away weight A) = CartesianMonoidalCategory.snd _ _ := by
  rw [unfoldCyl,Iso.trans_hom,Iso.symm_hom,Category.assoc,
    (act_square (away weight A) K).isoPullback_inv_snd]
  exact (square _ _).isoPullback_hom_snd

theorem cylinder_end (b : Bool) :
    endPoint b (pullback K.hom A.hom) ≫ (unfoldCyl K A).hom = sub K (enter A b) := by
  apply (act_square (away weight A) K).hom_ext
  · rw [Category.assoc,cyl_image,act_second]
    ext P d x
    rfl
  · have e : enter A b ≫ away weight A = 𝟙 A := Over.OverMorphism.ext (endPoint_snd _ _)
    rw [Category.assoc,cyl_away,endPoint_snd,← sub_comp,e]
    apply pullback.hom_ext
    · rw [Category.id_comp,act_first]
    · rw [Category.id_comp,act_second]
      exact (Category.comp_id _).symm

end HomotopyPushout
end RSTT.Triangulated
