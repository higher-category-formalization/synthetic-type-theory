import RepresentableYoneda.Faces
import RepresentableYoneda.Components

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty Opposite
open HigherToposTheory HigherToposTheory.BisimplicialReedy
open LeanFormalizations.CompleteSegalSpaces
open ReedySliceRestriction YonedaArrowComparison
open scoped Simplicial SSet.modelCategoryQuillen

namespace RSTT.Simplicial.Split.Representable
open VerticalSlice
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 310000
set_option maxRecDepth 4096

variable {A B E X : BisimplicialSet.{u}} {K L : SSet.{u}}
open LeanFormalizations.Quasicategories
variable (a b c : Vertex X)

theorem cancelCone {f g : K ⟶ (R a).obj (op ⦋0⦌)} (h : f ≫ cone a 0 = g ≫ cone a 0) : f = g := by
  apply NatTrans.ext
  funext j
  exact ConcreteCategory.hom_ext _ _ fun z =>
    cone_inj a (m := 0) (j := j) (ConcreteCategory.congr_hom (NatTrans.congr_app h j) z)

theorem duplicate_proj : duplicate a ≫ (rep a).app (op ⦋1⦌) = cone a 0 := by
  have h : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ := by
    ext i; fin_cases i <;> rfl
  rw [cone_zero,← Category.assoc,duplicate_cone,Category.assoc,d,dbl,
    ← CategoryTheory.Functor.map_comp,← op_comp,h,op_id,CategoryTheory.Functor.map_id,Category.comp_id]

theorem duplicate_face : duplicate a ≫ face a 0 = 𝟙 _ := by
  have h : SimplexCategory.δ (Fin.succ (0 : Fin 2)) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ := by
    ext i; fin_cases i <;> rfl
  have w : duplicate a ≫ face a 0 ≫ cone a 0 = cone a 0 := by
    rw [cone_face,← Category.assoc,duplicate_cone,Category.assoc,d,dbl,
      ← CategoryTheory.Functor.map_comp,← op_comp,h,op_id,CategoryTheory.Functor.map_id,Category.comp_id]
  rw [← Category.assoc] at w
  exact cancelCone a (w.trans (Category.id_comp _).symm)

theorem duplicate_source :
    duplicate a ≫ face a 1 =
      drop _ ≫ verticalPoint (covariantRepresentableIdentityMap X a) := by
  have h : SimplexCategory.δ (Fin.succ (1 : Fin 2)) ≫ SimplexCategory.σ (0 : Fin 2) =
      SimplexCategory.σ (0 : Fin 1) ≫ ⦋0⦌.const ⦋1⦌ 0 := by
    ext i; fin_cases i <;> rfl
  have u : cone a 0 ≫ X.map (⦋0⦌.const ⦋1⦌ 0).op = drop _ ≫ SSet.const a := by
    ext j z
    exact (covariantRepresentableObjEquiv X a 0 j z).property
  have v : verticalPoint (covariantRepresentableIdentityMap X a) ≫ cone a 0 =
      SSet.const a ≫ X.map (SimplexCategory.σ (0 : Fin 1)).op := by
    rw [← readUnit,← identity_edge,ident,evaluation]
    simp only [Category.assoc,compare_edge]
  have w : (duplicate a ≫ face a 1) ≫ cone a 0 =
      (drop _ ≫ verticalPoint (covariantRepresentableIdentityMap X a)) ≫ cone a 0 := by
    rw [Category.assoc,cone_face,← Category.assoc,duplicate_cone,Category.assoc,d,dbl,
      ← CategoryTheory.Functor.map_comp,← op_comp,h,op_comp,CategoryTheory.Functor.map_comp,
      ← Category.assoc,u,Category.assoc,Category.assoc,v]
  exact cancelCone a w

end
end RSTT.Simplicial.Split.Representable
