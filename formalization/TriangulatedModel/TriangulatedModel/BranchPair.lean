import TriangulatedModel.ModalLet

/-!
# The exact branch substitution

The change of context used by dependent elimination pairs the projection
with an introduction applied to variable zero. The composite lock is
expanded using its specified comparison.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived Simplicial
open RSTT.LICS RSTT.LICS.Mode
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
attribute [local instance] kanQuillenModelCategory

open ModeAction
namespace Locked
variable {Γ : Cubes.{u}} (ν μ : Mode) (A : Family ((lock μ).obj ((lock ν).obj Γ)))
    (R : Factor μ A)

def branchArgument : (nestedSubst ν μ A (first ν μ A)).Value :=
  ⟨(compLock ν μ).hom.app _ ≫ (newest (ν ⋆ μ) (combined ν μ A)).val,by
    have e : (newest (ν ⋆ μ) (combined ν μ A)).val ≫ A.d.p =
        (lock (ν ⋆ μ)).map (first ν μ A) ≫ (compLock ν μ).inv.app Γ ≫ A.name :=
      (newest (ν ⋆ μ) (combined ν μ A)).2
    change (_ ≫ _) ≫ A.d.p = (lock ν ⋙ lock μ).map (first ν μ A) ≫ A.name
    rw [Category.assoc,e,← Category.assoc,← (compLock ν μ).hom.naturality,
      Category.assoc,Iso.hom_inv_id_app_assoc]⟩

def branchTerm : (subst ν (boxAt μ A R) (first ν μ A)).Value :=
  let a := introAt μ (nestedSubst ν μ A (first ν μ A)) R (branchArgument ν μ A)
  ⟨a.val,a.2.trans (name_subst μ A ((lock ν).map (first ν μ A)))⟩

theorem branchArgument_coord :
    (adj ν).homEquiv _ _ ((adj μ).homEquiv _ A.d.E (branchArgument ν μ A).val) =
      second ν μ A ≫ (compose ν μ).inv.app A.d.E := by
  apply (cancel_mono ((compose ν μ).hom.app A.d.E)).mp
  rw [← transpose_comp,Category.assoc (second ν μ A),Iso.inv_hom_id_app]
  have e : (compLock ν μ).inv.app _ ≫ (branchArgument ν μ A).val =
      (newest (ν ⋆ μ) (combined ν μ A)).val :=
    Iso.inv_hom_id_app_assoc (compLock ν μ) _ _
  rw [e]
  exact ((adj (ν ⋆ μ)).homEquiv _ _).apply_symm_apply (second ν μ A) |>.trans
    (Category.comp_id _).symm

theorem branch_pair :
    branch ν μ A R = pair ν (boxAt μ A R) (first ν μ A) (branchTerm ν μ A R) := by
  apply (square ν _).hom_ext
  · rw [branch_coord,pair_coord]
    change _ = (adj ν).homEquiv _ R.q.left
      ((adj μ).homEquiv _ A.d.E (branchArgument ν μ A).val ≫ R.i.left)
    rw [Adjunction.homEquiv_naturality_right,branchArgument_coord,Category.assoc]
  · rw [branch_projection,pair_projection]

end Locked
end RSTT.Triangulated.Context
