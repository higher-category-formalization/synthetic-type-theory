import RepresentableYoneda.Compose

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
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {A B E X : BisimplicialSet.{u}} {K L : SSet.{u}}
open LeanFormalizations.Quasicategories
variable (a b c : Vertex X)

open scoped CategoryTheory.Prod
variable {m n j k : ℕ}

/-- The ordinal map induced by joining with a point on the left. -/
def prolong (θ : ⦋j⦌ ⟶ ⦋m⦌) : ⦋j + 1⦌ ⟶ ⦋m + 1⦌ :=
  SSet.stdSimplex.{u}.preimage
    ((prefixPointJoinStdIso j).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.stdSimplex.map θ) ≫
      (prefixPointJoinStdIso m).hom)

theorem prolong_map (θ : ⦋j⦌ ⟶ ⦋m⦌) :
    SSet.stdSimplex.{u}.map (prolong.{u} θ) =
      (prefixPointJoinStdIso j).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.stdSimplex.map θ) ≫
        (prefixPointJoinStdIso m).hom := SSet.stdSimplex.map_preimage _

theorem prolong_zero (θ : ⦋j⦌ ⟶ ⦋m⦌) : (prolong.{u} θ).toOrderHom 0 = 0 := by
  have e : SimplexCategory.const ⦋0⦌ ⦋j + 1⦌ 0 ≫ prolong.{u} θ =
      SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0 := by
    apply SSet.stdSimplex.{u}.map_injective
    rw [CategoryTheory.Functor.map_comp,prolong_map,← prefixPointJoinStdIso_point,Category.assoc,
      Iso.hom_inv_id_assoc,← Category.assoc,LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,Category.id_comp,
      prefixPointJoinStdIso_point]
  exact congrArg (fun f => f.toOrderHom 0) e

theorem prolong_succ (θ : ⦋j⦌ ⟶ ⦋m⦌) (i : Fin (j+1)) :
    (prolong.{u} θ).toOrderHom i.succ = (θ.toOrderHom i).succ := by
  have e : SimplexCategory.δ (0 : Fin (j+2)) ≫ prolong.{u} θ =
      θ ≫ SimplexCategory.δ (0 : Fin (m+2)) := by
    apply SSet.stdSimplex.{u}.map_injective
    rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,prolong_map]
    change SSet.stdSimplex.δ (0 : Fin (j+2)) ≫ _ =
      _ ≫ SSet.stdSimplex.δ (0 : Fin (m+2))
    rw [← prefixPointJoinStdIso_base,Category.assoc,Iso.hom_inv_id_assoc,
      ← Category.assoc,LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,Category.assoc,prefixPointJoinStdIso_base]
  have q := congrArg (fun f => f.toOrderHom i) e
  change (prolong.{u} θ).toOrderHom (Fin.succAbove 0 i) = Fin.succAbove 0 (θ.toOrderHom i) at q
  simpa using q


theorem prolong_face (i : Fin 2) :
    prolong.{u} (SimplexCategory.δ i) = SimplexCategory.δ i.succ := by
  ext t
  fin_cases t
  · apply (congrArg Fin.val (prolong_zero.{u} (SimplexCategory.δ i))).trans
    fin_cases i <;> rfl
  · apply (congrArg Fin.val (prolong_succ.{u} (SimplexCategory.δ i) 0)).trans
    fin_cases i <;> rfl

abbrev R := covariantRepresentable X a
abbrev face (i : Fin 2) := (R a).map (SimplexCategory.δ i).op
abbrev d (X : BisimplicialSet.{u}) (i : Fin 3) := X.map (SimplexCategory.δ i).op

theorem cone_face (i : Fin 2) : face a i ≫ cone a 0 = cone a 1 ≫ d X i.succ := by
  ext j z
  let Y := horizontalColumn X j
  let t : (LeanFormalizations.Quasicategories.simplicialJoinUnderLeft (Δ[0] : SSet.{u})).obj Δ[1] ⟶
      Under.mk (SSet.const (X := (Δ[0] : SSet.{u})) (Y := Y) (vertexInColumn X a j)) := z
  change SSet.yonedaEquiv (X := Y) ((prefixPointJoinStdIso 0).inv ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 Δ[0] ×ₘ SSet.stdSimplex.map (SimplexCategory.δ i)) ≫ t.right) =
    Y.map (SimplexCategory.δ i.succ).op (SSet.yonedaEquiv (X := Y)
      ((prefixPointJoinStdIso 1).inv ≫ t.right))
  rw [← prolong_face.{u} i,SSet.yonedaEquiv_naturality,prolong_map,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc]

theorem cone_zero : (rep a).app (op ⦋1⦌) = cone a 1 ≫ d X 0 := by
  ext j z
  exact covariantRepresentableProjection_objEquiv X a 1 j z

abbrev dbl (X : BisimplicialSet.{u}) := X.map (SimplexCategory.σ (0 : Fin 2)).op

theorem cone_inj {m : ℕ} {j : SimplexCategoryᵒᵖ} :
    Function.Injective ((cone a m).app j) :=
  fun _ _ h => (covariantRepresentableObjEquiv X a m j).injective (Subtype.ext h)

/-- The canonical triangle obtained by repeating the first vertex. -/
def duplicate : (R a).obj (op ⦋0⦌) ⟶ (R a).obj (op ⦋1⦌) where
  app j := ↾fun z => (covariantRepresentableObjEquiv X a 1 j).symm
    ⟨(cone a 0 ≫ dbl X).app j z,by
      have h : ⦋0⦌.const ⦋2⦌ 0 ≫ SimplexCategory.σ (0 : Fin 2) = ⦋0⦌.const ⦋1⦌ 0 := rfl
      change (cone a 0 ≫ dbl X ≫ X.map (⦋0⦌.const ⦋2⦌ 0).op).app j z = _
      rw [dbl,← CategoryTheory.Functor.map_comp,← op_comp,h]
      exact (covariantRepresentableObjEquiv X a 0 j z).property⟩
  naturality j k i := by
    apply ConcreteCategory.hom_ext
    intro z
    apply cone_inj a (m := 1)
    change (cone a 1).app k ((covariantRepresentableObjEquiv X a 1 k).symm _) =
      (cone a 1).app k (((R a).obj _).map i ((covariantRepresentableObjEquiv X a 1 j).symm _))
    rw [NatTrans.naturality_apply (cone a 1) i]
    change ((covariantRepresentableObjEquiv X a 1 k) ((covariantRepresentableObjEquiv X a 1 k).symm _)).val =
      (X.obj _).map i ((covariantRepresentableObjEquiv X a 1 j) ((covariantRepresentableObjEquiv X a 1 j).symm _)).val
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact NatTrans.naturality_apply (cone a 0 ≫ dbl X) i z

theorem duplicate_cone : duplicate a ≫ cone a 1 = cone a 0 ≫ dbl X := by
  ext j z
  change ((covariantRepresentableObjEquiv X a 1 j) ((covariantRepresentableObjEquiv X a 1 j).symm _)).val = _
  rw [Equiv.apply_symm_apply]
  rfl

end
end RSTT.Simplicial.Split.Representable
