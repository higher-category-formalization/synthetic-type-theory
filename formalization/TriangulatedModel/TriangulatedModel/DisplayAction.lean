import TriangulatedModel.FiberMap

/-!
# The vertical map selected by the actual modal action

The name at the counit is the identity. Evaluate the computation
on its generic variable to recover a map of the new displays.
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

abbrev raw (S : Over B) := Over.mk ((read μ).map S.hom)
variable (m : S ⟶ T)
  (P : Replacement (raw μ S)) (Q : Replacement (raw μ T))
  (x : (lock μ).obj Γ ⟶ B) (k : Δ ⟶ Γ)

abbrev name := (adj μ).homEquiv Γ B x
abbrev applied := Locked.Mapping.body μ (family S x) (family T x) P Q (term m x)
abbrev image := Locked.Mapping.action μ (family S x) (family T x) P Q (term m x)

@[reassoc] theorem over :
    (applied μ m P Q x).val ≫ Q.q.hom =
      (family P.q (name μ x)).projection ≫ name μ x :=
  (applied μ m P Q x).2

theorem promoted :
    Locked.promote μ (family S x) P ≫ (applied μ m P Q x).val =
      Locked.coord μ (family S x) ≫ (read μ).map m.left ≫ Q.i.left := by
  rw [applied,Locked.Mapping.body_beta,Locked.Mapping.introduced,beta,
    Locked.Mapping.bind_coord_assoc,Adjunction.homEquiv_naturality_right]
  change ((adj μ).homEquiv _ _ (((adj μ).homEquiv _ _).symm _) ≫ _) ≫ _ = _
  rw [Equiv.apply_symm_apply,Category.assoc]

abbrev generic (B : Cubes.{u}) := (adj μ).counit.app B

theorem generic_name : name μ (generic μ B) = 𝟙 _ := by
  rw [name,generic,Adjunction.homEquiv_unit,Adjunction.right_triangle_components]

def identify : P.q.left ⟶ (family P.q (name μ (generic μ B))).total :=
  pullback.lift P.q.hom (𝟙 _)
    ((congrArg (P.q.hom ≫ ·) (generic_name μ)).trans ((Category.comp_id _).trans
      (Category.id_comp _).symm))

omit [Fibration S.hom] in
@[reassoc] theorem identify_projection :
    identify μ P ≫ (family P.q (name μ (generic μ B))).projection = P.q.hom :=
  pullback.lift_fst _ _ _

omit [Fibration S.hom] in
@[reassoc] theorem identify_coord :
    identify μ P ≫ (family P.q (name μ (generic μ B))).coord = 𝟙 _ :=
  pullback.lift_snd _ _ _

def action : P.q ⟶ Q.q :=
  Over.homMk (identify μ P ≫ (applied μ m P Q (generic μ B)).val) (by
    rw [Category.assoc,over,identify_projection_assoc,generic_name,Category.comp_id])

theorem generic_applied :
    (applied μ m P Q (generic μ B)).val =
      (family P.q (name μ (generic μ B))).coord ≫ (action μ m P Q).left := by
  let Z := family P.q (name μ (generic μ B))
  have w : Z.coord ≫ identify μ P = 𝟙 _ := by
    apply Z.square.hom_ext
    · rw [Category.assoc,identify_coord]
      exact (Category.comp_id Z.coord).trans (Category.id_comp _).symm
    · rw [Category.assoc,identify_projection,Category.id_comp]
      exact Z.square.w.trans ((congrArg (Z.projection ≫ ·) (generic_name μ)).trans
        (Category.comp_id _))
  change _ = Z.coord ≫ identify μ P ≫ (applied μ m P Q (generic μ B)).val
  rw [← Category.assoc,w,Category.id_comp]

theorem action_beta :
    P.i.left ≫ (action μ m P Q).left = (read μ).map m.left ≫ Q.i.left := by
  let A := family S (generic μ B)
  let l : (read μ).obj S.left ⟶ Locked.total μ A :=
    pullback.lift ((read μ).map S.hom) (𝟙 _)
      ((congrArg ((read μ).map S.hom ≫ ·) (generic_name μ)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  have r : l ≫ Locked.coord μ A = 𝟙 _ := pullback.lift_snd _ _ _
  have h := promoted μ m P Q (generic μ B)
  rw [generic_applied] at h
  change Locked.promote μ A P ≫ (Locked.boxAt μ A P).coord ≫ _ =
    Locked.coord μ A ≫ _ at h
  rw [Locked.promote_snd_assoc] at h
  have e := congrArg (l ≫ ·) h
  rw [← Category.assoc,r,Category.id_comp,← Category.assoc,r,Category.id_comp] at e
  exact e

end Context.FiberMap
end RSTT.Triangulated
