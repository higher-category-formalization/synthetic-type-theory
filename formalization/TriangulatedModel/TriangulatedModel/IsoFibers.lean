import TriangulatedModel.PathTuple

/-!
# Contractions of homotopy fibers by based induction

The function can be any isomorphism after the prescribed base
change. At a target y the center is the inverse image with reflexivity.
For an arbitrary pair in the fiber, split the pair and apply based
induction to its path component.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace IsoFibers
open Fibers Universe.Split

variable {B X : Cubes.{u}} {p q : Over B}
    [Fibration p.hom] [Fibration q.hom] (f : p ⟶ q) (x : X ⟶ B)

abbrev family (p : Over B) [Fibration p.hom] (x : X ⟶ B) : Family X :=
  ⟨⟨_,_,p.hom,inferInstance⟩,x⟩

abbrev applied : (family p x).total ⟶ (family q x).total :=
  ((act f).app (Over.mk x)).left

theorem applied_coord :
    applied f x ≫ (family q x).coord = (family p x).coord ≫ f.left :=
  act_second f _

theorem applied_proj :
    applied f x ≫ (family q x).projection = (family p x).projection :=
  act_first f _

variable [IsIso (applied f x)]

def inversePt : (family q x).total ⟶ p.left := inv (applied f x) ≫ (family p x).coord

@[reassoc] theorem inverse_image : inversePt f x ≫ f.left = (family q x).coord := by
  rw [inversePt,Category.assoc,← applied_coord,IsIso.inv_hom_id_assoc]

def center : (family q x).total ⟶ graph f := inversePt f x ≫ enter f

@[reassoc] theorem center_proj : center f x ≫ project f = (family q x).coord := by
  rw [center,Category.assoc,enter_project,inverse_image]

def tuple : (family q x).pathTel.total ⟶ graph f :=
  pullback.lift ((family q x).initial ≫ inversePt f x) (family q x).middle (by
    rw [Category.assoc,inverse_image]
    exact (family q x).tel_left.symm)

@[reassoc] theorem tuple_arg :
    tuple f x ≫ arg f = (family q x).initial ≫ inversePt f x := pullback.lift_fst _ _ _

@[reassoc] theorem tuple_path :
    tuple f x ≫ path f = (family q x).middle := pullback.lift_snd _ _ _

@[reassoc] theorem tuple_project : tuple f x ≫ project f =
    (family q x).finalPt ≫ (family q x).coord := by
  rw [project,← Category.assoc,tuple_path,Family.finalPt_coord]

@[reassoc] theorem tuple_refl :
    (family q x).reflTel ≫ tuple f x = center f x := by
  apply pullback.hom_ext
  · have e : enter f ≫ arg f = 𝟙 _ := pullback.lift_fst _ _ _
    change (_ ≫ _) ≫ arg f = (inversePt f x ≫ enter f) ≫ arg f
    rw [Category.assoc,tuple_arg,Family.refl_initial_assoc,Category.assoc,e,Category.comp_id]
  · have e : enter f ≫ path f = f.left ≫ Identity.refl q.hom := pullback.lift_snd _ _ _
    change (_ ≫ _) ≫ path f = (inversePt f x ≫ enter f) ≫ path f
    rw [Category.assoc,tuple_path,Family.refl_middle,Category.assoc,e,inverse_image_assoc]

def motive : Family (family q x).pathTel.total :=
  ⟨⟨_,_,Identity.eval (project f),by
      have := project_fibration f
      exact Identity.fibration _ _ _ _⟩,
    pullback.lift ((family q x).finalPt ≫ center f x) (tuple f x)
      (by rw [Category.assoc,center_proj,tuple_project])⟩

def branch : ((motive f x).pull (family q x).reflTel).Value :=
  ⟨center f x ≫ Identity.refl (project f),by
    change (_ ≫ _) ≫ Identity.eval _ = _ ≫ pullback.lift _ _ _
    rw [Category.assoc,Identity.refl_over]
    apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc,pullback.lift_fst,pullback.lift_fst,
        Family.refl_final_assoc,Category.comp_id]
    · rw [Category.assoc,Category.assoc,pullback.lift_snd,pullback.lift_snd,tuple_refl,
        Category.comp_id]⟩

def pointTo : (motive f x).Value :=
  (family q x).again.basedJ (family q x).var (motive f x) (branch f x)

theorem pointTo_beta : substitute (pointTo f x) (family q x).reflTel = branch f x :=
  (family q x).again.basedJ_beta _ _ _

end IsoFibers
end RSTT.Triangulated.Context
