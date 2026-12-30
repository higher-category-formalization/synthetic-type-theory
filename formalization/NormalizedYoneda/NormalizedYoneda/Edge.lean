import NormalizedYoneda.End

/-! The edge of twisted arrows from an endomorphism to the identity. -/
open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories HigherToposTheory
open scoped Simplicial
namespace RSTT.NormalizedYoneda
open TwistedTransfer TwistedTransfer.Laws RSTT.Simplicial Corepresentation
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200

open SSet AugmentedSimplexCategory

private def repeatTarget : twistedArrowOrdinal.obj ⦋1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.σ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2)

section
variable {X : SSet.{u}} {x : X _⦋0⦌} (e : X.Edge x x)

def toIdentity : (Δ[1] : SSet.{u}) ⟶ twistedArrow X :=
  SSet.yonedaEquiv.symm (X.map repeatTarget.op e.edge)

theorem toIdentity_start :
    stdSimplex.δ (1 : Fin 2) ≫ toIdentity e =
      SSet.const (Y := twistedArrow X) e.edge := by
  apply SSet.yonedaEquiv.injective
  erw [CosimplicialObject.δ, ← SSet.yonedaEquiv_naturality,toIdentity,
      Equiv.apply_symm_apply,SSet.yonedaEquiv_const]
  change X.map (twistedArrowOrdinal.map (SimplexCategory.δ (1 : Fin 2))).op
    (X.map repeatTarget.op e.edge) = e.edge
  erw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp,
    show twistedArrowOrdinal.map (SimplexCategory.δ (1 : Fin 2)) ≫ repeatTarget =
      𝟙 ⦋1⦌ by decide, op_id,X.map_id]
  rfl

theorem toIdentity_end :
    stdSimplex.δ (0 : Fin 2) ≫ toIdentity e =
      SSet.const (Y := twistedArrow X) (SSet.Edge.id x).edge := by
  apply SSet.yonedaEquiv.injective
  erw [CosimplicialObject.δ, ← SSet.yonedaEquiv_naturality,toIdentity,
      Equiv.apply_symm_apply,SSet.yonedaEquiv_const]
  change X.map (twistedArrowOrdinal.map (SimplexCategory.δ (0 : Fin 2))).op
    (X.map repeatTarget.op e.edge) = (SSet.Edge.id x).edge
  erw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp,
    show twistedArrowOrdinal.map (SimplexCategory.δ (0 : Fin 2)) ≫ repeatTarget =
      SimplexCategory.σ 0 ≫ SimplexCategory.δ 0 by decide, op_comp,X.map_comp,
      ConcreteCategory.comp_apply, show X.map (SimplexCategory.δ 0).op e.edge = x from e.tgt_eq]
  rfl

theorem toIdentity_source : toIdentity e ≫ twistedArrowSource X =
    SSet.yonedaEquiv.symm e.edge := by
  apply SSet.yonedaEquiv.injective
  erw [SSet.yonedaEquiv_comp,toIdentity,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
    twistedArrowSource_app, ← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp,
    show inl' ⦋1⦌ ⦋1⦌ ≫ repeatTarget = 𝟙 _ by decide, op_id, X.map_id]
  rfl

theorem toIdentity_target : toIdentity e ≫ twistedArrowTarget X =
    SSet.const (opObjEquiv.symm x) := by
  apply SSet.yonedaEquiv.injective
  apply opObjEquiv.injective
  rw [SSet.yonedaEquiv_comp,toIdentity,Equiv.apply_symm_apply,
    twistedArrowTarget_app]
  change X.map (inr' ⦋1⦌ ⦋1⦌).op (X.map repeatTarget.op e.edge) = _
  erw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp,
    show inr' ⦋1⦌ ⦋1⦌ ≫ repeatTarget =
      SimplexCategory.σ 0 ≫ SimplexCategory.δ 0 by decide, op_comp, X.map_comp,
      ConcreteCategory.comp_apply, show X.map (SimplexCategory.δ 0).op e.edge = x from e.tgt_eq]
  change X.map (SimplexCategory.σ 0).op x =
    opObjEquiv (SSet.yonedaEquiv (SSet.const (opObjEquiv.symm x) : Δ[1] ⟶ _))
  have h : (SSet.const (opObjEquiv.symm x) : Δ[1] ⟶ _) =
      stdSimplex.σ (0 : Fin 1) ≫ (SSet.const (opObjEquiv.symm x) : Δ[0] ⟶ _) := by
    erw [SSet.comp_const]
  erw [h,CosimplicialObject.σ, ← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_const]
  change _ = X.map (SimplexCategory.rev.map (SimplexCategory.σ 0)).op x
  erw [show SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1)) = SimplexCategory.σ 0 by decide]
  rfl

end

end
end RSTT.NormalizedYoneda
