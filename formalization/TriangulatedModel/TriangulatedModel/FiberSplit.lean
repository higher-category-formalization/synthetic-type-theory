import TriangulatedModel.IsoFibers

/-! # Splitting the fiber variable and abstracting the contraction -/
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
section
variable {Y : Cubes.{u}} (z : Y ⟶ graph f) (d : Y ⟶ (family q x).total)
    (w : z ≫ project f = d ≫ (family q x).coord)

def firstPt (h : z ≫ project f = d ≫ (family q x).coord) : Y ⟶ (family p x).total :=
  (family p x).square.lift (z ≫ arg f) (d ≫ (family q x).projection) (by
    change (_ ≫ _) ≫ p.hom = (_ ≫ _) ≫ x
    have k : (family q x).coord ≫ q.hom = (family q x).projection ≫ x :=
      (family q x).square.w
    rw [Category.assoc,arg_project,← Category.assoc,h,Category.assoc,k,Category.assoc])

@[reassoc] theorem firstPt_coord :
    firstPt f x z d w ≫ (family p x).coord = z ≫ arg f := (family p x).square.lift_fst _ _ _

@[reassoc] theorem firstPt_proj :
    firstPt f x z d w ≫ (family p x).projection = d ≫ (family q x).projection :=
  (family p x).square.lift_snd _ _ _

theorem start_eq (h : z ≫ project f = d ≫ (family q x).coord) :
    (z ≫ path f) ≫ Contracts.src q.hom = (firstPt f x z d h ≫ applied f x) ≫ (family q x).coord := by
  have c : arg f ≫ f.left = path f ≫ Contracts.src q.hom := pullback.condition
  rw [Category.assoc,Category.assoc,applied_coord,← Category.assoc _ (family p x).coord,
    firstPt_coord,Category.assoc,c]

def split (h : z ≫ project f = d ≫ (family q x).coord) : Y ⟶ (family q x).pathTel.total :=
  (family q x).pathTuple _ (z ≫ path f) (start_eq f x z d h)

@[reassoc] theorem split_final : split f x z d w ≫ (family q x).finalPt = d := by
  apply Family.tuple_final
  · rw [Category.assoc]
    exact w
  · rw [Category.assoc,applied_proj,firstPt_proj]

variable [IsIso (applied f x)]
@[reassoc] theorem split_tuple : split f x z d w ≫ tuple f x = z := by
  apply pullback.hom_ext
  · change _ ≫ arg f = _ ≫ arg f
    rw [Category.assoc,tuple_arg,split,← Category.assoc,Family.tuple_first,inversePt,
      Category.assoc,IsIso.hom_inv_id_assoc,firstPt_coord]
  · change _ ≫ path f = _ ≫ path f
    rw [Category.assoc,tuple_path,split,Family.tuple_path]

end
variable [IsIso (applied f x)]
abbrev C := pullback (center f x) (Identity.left (project f))
abbrev basePt : C f x ⟶ (family q x).total := pullback.fst _ _
abbrev pairPt : C f x ⟶ pullback (project f) (project f) := pullback.snd _ _
abbrev fiberPt := pairPt f x ≫ Identity.right (project f)

theorem fiber_over : fiberPt f x ≫ project f = basePt f x ≫ (family q x).coord := by
  have c : basePt f x ≫ center f x = pairPt f x ≫ Identity.left (project f) := pullback.condition
  have e : Identity.left (project f) ≫ project f = Identity.right (project f) ≫ project f :=
    pullback.condition
  rw [fiberPt,Category.assoc,← e,← Category.assoc,← c,Category.assoc,center_proj]

abbrev decompose := split f x _ _ (fiber_over f x)

def contraction : C f x ⟶ Identity.Path (project f) :=
  decompose f x ≫ (pointTo f x).val

theorem contraction_over :
    contraction f x ≫ Identity.eval (project f) = pairPt f x := by
  have h : (pointTo f x).val ≫ Identity.eval (project f) = (motive f x).name := (pointTo f x).2
  rw [contraction,Category.assoc,h]
  apply pullback.hom_ext
  · change (_ ≫ pullback.lift _ _ _) ≫ Identity.left (project f) = _ ≫ Identity.left (project f)
    rw [Category.assoc,Identity.left,pullback.lift_fst,decompose,split_final_assoc]
    exact pullback.condition
  · change (_ ≫ pullback.lift _ _ _) ≫ Identity.right (project f) = _ ≫ Identity.right (project f)
    rw [Category.assoc,Identity.right,pullback.lift_snd,decompose,split_tuple]

def atTarget : (family q x).total ⟶ Contracts.object (project f) :=
  Products.abstraction _ _ (center f x) (contraction f x) (contraction_over f x)

theorem atTarget_center : atTarget f x ≫ Contracts.center (project f) = center f x :=
  Products.abstraction_over _ _ _ _ _

theorem atTarget_beta :
    Products.evaluate _ _ _ (atTarget f x) (atTarget_center f x) = contraction f x :=
  Products.beta _ _ _ _ _

theorem atTarget_over :
    atTarget f x ≫ Contracts.display (project f) = (family q x).coord := by
  rw [Contracts.display,← Category.assoc,atTarget_center,center_proj]

def proof : X ⟶ Fibers.isEquiv f :=
  Products.abstraction _ _ x (atTarget f x) (atTarget_over f x)

theorem proof_over : proof f x ≫ Fibers.proof f = x :=
  Products.abstraction_over _ _ _ _ _

theorem proof_beta :
    Products.evaluate _ _ _ (proof f x) (proof_over f x) = atTarget f x :=
  Products.beta _ _ _ _ _

end IsoFibers
end RSTT.Triangulated.Context
