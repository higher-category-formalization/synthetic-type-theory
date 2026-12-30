import TriangulatedModel.PresentedArrow
import TriangulatedModel.ModalMapChange

/-! # Naming a vertical morphism as a split arrow -/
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

open RSTT.LICS
namespace Context.FiberMap
open ModeAction Universe.Split
variable {Γ Δ B : Cubes.{u}} {S T : Over B} [Fibration S.hom] [Fibration T.hom]
  (m : S ⟶ T) (x : Γ ⟶ B) (k : Δ ⟶ Γ)


def family (S : Over B) [Fibration S.hom] (x : Γ ⟶ B) : Family Γ :=
  ⟨⟨_,_,S.hom,inferInstance⟩,x⟩

def body : ((family T x).pull (family S x).projection).Value :=
  ⟨(family S x).coord ≫ m.left,by
    change (_ ≫ _) ≫ T.hom = _
    rw [Category.assoc,Over.w]
    exact (family S x).square.w⟩

def term : (arrow (family S x) (family T x)).Value :=
  (family S x).lam _ (body m x)

@[reassoc] theorem beta :
    ((family S x).body _ (term m x)).val = (family S x).coord ≫ m.left := by
  rw [term,Family.beta]
  rfl

@[reassoc] theorem apply (a : (family S x).Value) :
    ((family S x).app _ (term m x) a).val = a.val ≫ m.left := by
  rw [term,Family.app_beta]
  exact Family.graph_coord_assoc _ _ _

theorem change :
    (term m (k ≫ x)).val = k ≫ (term m x).val := by
  let A := family S x
  let C := family T x
  refine Eq.trans ?_ (congrArg Subtype.val (A.lam_pull (C.pull A.projection) (body m x) k))
  refine Locked.lam_of_variables A.d C.d (k ≫ x) (k ≫ x)
    ((family S (k ≫ x)).projection ≫ k ≫ x) (A.lift k ≫ A.projection ≫ x)
    (body m (k ≫ x)) (substitute (body m x) (A.lift k)) rfl ?_
  intro W a b _ e
  change a ≫ (A.pull k).coord ≫ m.left = b ≫ A.lift k ≫ A.coord ≫ m.left
  rw [Family.lift_coord_assoc,← Category.assoc,← Category.assoc b]
  exact congrArg (· ≫ m.left) e

end Context.FiberMap
end RSTT.Triangulated
