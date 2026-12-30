import TriangulatedModel.DisplayAction

/-!
# Reindexing the recovered vertical action

The modal function at any name is the split arrow of the
vertical action at that name. This is an equality of terms.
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

open RSTT.LICS
namespace Context.FiberMap
open ModeAction Universe.Split
variable {Γ Δ B : Cubes.{u}} {S T : Over B} [Fibration S.hom] [Fibration T.hom]

variable (μ : Mode)

variable (m : S ⟶ T)
  (P : Replacement (raw μ S)) (Q : Replacement (raw μ T))
  (x : (lock μ).obj Γ ⟶ B) (k : Δ ⟶ Γ)


theorem applied_change :
    (applied μ m P Q ((lock μ).map k ≫ x)).val =
      Locked.Mapping.promoteLift μ (family S x) P k ≫ (applied μ m P Q x).val :=
  Locked.Mapping.body_change μ (family S x) (family T x) P Q (term m x) k
    (term m _) (change m x _)

theorem image_change :
    (image μ m P Q ((lock μ).map k ≫ x)).val = k ≫ (image μ m P Q x).val :=
  Locked.Mapping.action_change μ (family S x) (family T x) P Q (term m x) k
    (term m _) (change m x _)

theorem vertical :
    (applied μ m P Q x).val = (family P.q (name μ x)).coord ≫ (action μ m P Q).left := by
  suffices h : ∀ (y : Γ ⟶ (read μ).obj B),
      (applied μ m P Q ((lock μ).map y ≫ generic μ B)).val =
        (family P.q (name μ ((lock μ).map y ≫ generic μ B))).coord ≫
          (action μ m P Q).left by
    have w : (lock μ).map (name μ x) ≫ generic μ B = x := by
      exact ((adj μ).homEquiv_counit _ _ (name μ x)).symm.trans
        (((adj μ).homEquiv _ _).symm_apply_apply _)
    specialize h (name μ x)
    rw [w] at h
    exact h
  intro y
  rw [applied_change,generic_applied,← Category.assoc]
  exact congrArg (· ≫ (action μ m P Q).left)
    (Locked.Mapping.promoteLift_coord μ (family S (generic μ B)) P y)

theorem image_eq :
    image μ m P Q x = term (action μ m P Q) (name μ x) :=
  congrArg ((family P.q (name μ x)).lam ((family Q.q (name μ x)).pull
    (family P.q (name μ x)).projection)) (Subtype.ext (vertical μ m P Q x))

end Context.FiberMap
end RSTT.Triangulated
