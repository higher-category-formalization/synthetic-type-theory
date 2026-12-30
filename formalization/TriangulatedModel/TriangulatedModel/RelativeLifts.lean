import TriangulatedModel.RelativeCriterion

/-!
# Relative elimination along monos inverted on simplices

The restriction comparison is a trivial fibration. Its lifting
property at the vertex gives extension with strict computation.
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

namespace Simplicial.Relative
open MonoidalCategory MonoidalClosed
variable {X Y B U V : Cubes.{u}} (k : U ⟶ V) (p : X ⟶ B)


theorem vertex_pre (b : V ⟶ B) : vertex b ≫ along k B = vertex (k ≫ b) := by
  unfold vertex
  rw [Test.family_pre,← Category.assoc]
  exact congrArg (family U B _) ((congrArg (· ≫ b) (rightUnitor_naturality k)).trans
    (Category.assoc _ _ _))

theorem lift (h : trivialFibrations _ (test k p)) : HasLiftingProperty k p := by
  constructor
  intro a b sq
  let t := pullback.lift (vertex a) (vertex b)
    (show vertex a ≫ (mapping U).map p = vertex b ≫ along k B by
      rw [vertex_post,vertex_pre,sq.w])
  have : Cofibration (initial.to (𝟙_ SSet.{u})) :=
    (SSet.modelCategoryQuillen.cofibration_iff _).mpr inferInstance
  obtain ⟨_,_⟩ := (mem_trivialFibrations_iff _).mp h
  have z : CommSq (initial.to _) (initial.to _) (test k p) t :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let c := (family V X _).symm z.lift
  have l : k ▷ constant.obj (𝟙_ SSet.{u}) ≫ c = (ρ_ U).hom ≫ a := by
    apply (family U X _).injective
    rw [← Test.family_pre]
    unfold c
    rw [Equiv.apply_symm_apply,← test_first k p,← Category.assoc,z.fac_right]
    exact pullback.lift_fst _ _ _
  have r : c ≫ p = (ρ_ V).hom ≫ b := by
    apply (family V B _).injective
    refine ((parameters V).homEquiv_naturality_right c p).trans ?_
    change family V X _ c ≫ (mapping V).map p = _
    unfold c
    rw [Equiv.apply_symm_apply,← test_second k p,← Category.assoc,z.fac_right]
    exact pullback.lift_snd _ _ _
  refine CommSq.HasLift.mk' ⟨(ρ_ V).inv ≫ c,?_,?_⟩
  · rw [← Category.assoc,rightUnitor_inv_naturality,Category.assoc]
    exact (congrArg ((ρ_ U).inv ≫ ·) l).trans (Iso.inv_hom_id_assoc _ _)
  · rw [Category.assoc,r,Iso.inv_hom_id_assoc]

theorem eliminate [Fibration p] [Mono k] [IsIso (restrict.map k)] (h : Reflect.Local p) :
    HasLiftingProperty k p := lift k p (all_monos k p h)

end Simplicial.Relative
end RSTT.Triangulated
