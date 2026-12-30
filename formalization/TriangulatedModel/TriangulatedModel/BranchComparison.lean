import TriangulatedModel.BranchAssembly

/-!
# Naturality of the two presentations

Both descriptions of the geometric triple commute with change of
base. This yields the isomorphism between the restricted dependent
product and the sum of two branches with a product of path lifts.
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


namespace Branches
open Section Transport MonoidalClosed
variable (f : A ⟶ X) (g : A ⟶ Y) (Q : CylinderCone (rawSum f g))
  (M : Over Q.q.left)

open MonoidalCategory
variable {K L : Over B} (j : K ⟶ L)

theorem unfold_change (A : Over B) :
    (unfoldCyl K A).hom ≫ changeBase j (cyl A) =
      weight ◁ changeBase j A ≫ (unfoldCyl L A).hom := by
  apply (act_square (away weight A) L).hom_ext
  · rw [Category.assoc,change_second,cyl_image,Category.assoc,cyl_image,
      ← whiskerLeft_comp,change_second]
  · have e : changeBase j (cyl A) ≫ sub L (away weight A) =
        sub K (away weight A) ≫ changeBase j A :=
      (HomotopyPushout.natural (away weight A) j).symm
    rw [Category.assoc,e,← Category.assoc,cyl_away,Category.assoc,cyl_away]
    exact (CartesianMonoidalCategory.whiskerLeft_snd _ _).symm

theorem tube_change : tube f g K ≫ changeBase j (rawSum f g) =
    weight ◁ changeBase j A ≫ tube f g L := by
  have e : sub K (joint f g) ≫ changeBase j (rawSum f g) =
      changeBase j (cyl A) ≫ sub L (joint f g) := HomotopyPushout.natural (joint f g) j
  rw [tube,Category.assoc,e,← Category.assoc,unfold_change,Category.assoc,tube]

variable (x : L ⟶ atMap Q.i M)

abbrev transfer : (K ⟶ atMap Q.i M) ≃ (K ⟶ lifts f g Q M) :=
  (presentation f g Q M K).trans (triplesEquiv f g Q M).symm

theorem transfer_value :
    unpack f g Q M (transfer f g Q M x) = separate f g Q M L x :=
  (triplesEquiv f g Q M).apply_symm_apply _

theorem transfer_change :
    transfer f g Q M (j ≫ x) = j ≫ transfer f g Q M x := by
  apply unpack_injective f g Q M
  rw [transfer_value]
  apply Datum.ext
  · have h : j ≫ (unpack f g Q M (transfer f g Q M x)).l =
        (unpack f g Q M (j ≫ transfer f g Q M x)).l := by
      dsimp only [unpack]
      simp only [Category.assoc]
    rw [← h,transfer_value]
    apply read_ext
    dsimp only [separate]
    rw [read_write,read_natural,read_natural,read_write,← Category.assoc]
    exact (congrArg (· ≫ Section.read _ _ x)
      (show sub K (left f g) ≫ changeBase j (rawSum f g) =
        changeBase j X ≫ sub L (left f g) from HomotopyPushout.natural (left f g) j)).trans
      (Category.assoc _ _ _)
  · have h : j ≫ (unpack f g Q M (transfer f g Q M x)).r =
        (unpack f g Q M (j ≫ transfer f g Q M x)).r := by
      dsimp only [unpack]
      simp only [Category.assoc]
    rw [← h,transfer_value]
    apply read_ext
    dsimp only [separate]
    rw [read_write,read_natural,read_natural,read_write,← Category.assoc]
    exact (congrArg (· ≫ Section.read _ _ x)
      (show sub K (right f g) ≫ changeBase j (rawSum f g) =
        changeBase j Y ≫ sub L (right f g) from HomotopyPushout.natural (right f g) j)).trans
      (Category.assoc _ _ _)
  · rw [unpack_change,transfer_value]
    dsimp only [separate]
    rw [read_natural,← Category.assoc,tube_change,Category.assoc]

def rearrange : atMap Q.i M ⟶ lifts f g Q M := transfer f g Q M (𝟙 _)

theorem rearrange_apply : x ≫ rearrange f g Q M = transfer f g Q M x := by
  rw [rearrange,← transfer_change,Category.comp_id]

instance rearrange_iso : IsIso (rearrange f g Q M) := by
  rw [isIso_iff_yoneda_map_bijective]
  intro T
  change Function.Bijective (fun x : T ⟶ atMap Q.i M => x ≫ rearrange f g Q M)
  simp only [rearrange_apply]
  exact (transfer f g Q M).bijective

end Branches
end HomotopyPushout
end RSTT.Triangulated
