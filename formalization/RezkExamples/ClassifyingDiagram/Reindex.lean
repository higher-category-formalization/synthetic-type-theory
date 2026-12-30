import ClassifyingDiagram.Representable

/-!
# Naturality of the join description of a representable

Horizontal maps fix the extra column and act by the original map on the
remaining columns. Vertical maps act on the whole grid.
-/
namespace RSTT.ClassifyingDiagram
open CategoryTheory Opposite LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial MonoidalCategory
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod

variable {m n j k : ℕ}

/-- The ordinal map induced by joining with a point on the left. -/
def prolong (θ : ⦋j⦌ ⟶ ⦋m⦌) : ⦋j + 1⦌ ⟶ ⦋m + 1⦌ :=
  SSet.stdSimplex.{u}.preimage
    ((prefixPointJoinStdIso j).inv ≫
      simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.stdSimplex.map θ) ≫
      (prefixPointJoinStdIso m).hom)

theorem prolong_map (θ : ⦋j⦌ ⟶ ⦋m⦌) :
    SSet.stdSimplex.{u}.map (prolong.{u} θ) =
      (prefixPointJoinStdIso j).inv ≫
        simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.stdSimplex.map θ) ≫
        (prefixPointJoinStdIso m).hom := SSet.stdSimplex.map_preimage _

theorem prolong_zero (θ : ⦋j⦌ ⟶ ⦋m⦌) : (prolong.{u} θ).toOrderHom 0 = 0 := by
  have e : SimplexCategory.const ⦋0⦌ ⦋j + 1⦌ 0 ≫ prolong.{u} θ =
      SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0 := by
    apply SSet.stdSimplex.{u}.map_injective
    rw [Functor.map_comp,prolong_map,← prefixPointJoinStdIso_point,Category.assoc,
      Iso.hom_inv_id_assoc,← Category.assoc,simplicialJoinInl_naturality,Category.id_comp,
      prefixPointJoinStdIso_point]
  exact congrArg (fun f => f.toOrderHom 0) e

theorem prolong_succ (θ : ⦋j⦌ ⟶ ⦋m⦌) (i : Fin (j+1)) :
    (prolong.{u} θ).toOrderHom i.succ = (θ.toOrderHom i).succ := by
  have e : SimplexCategory.δ (0 : Fin (j+2)) ≫ prolong.{u} θ =
      θ ≫ SimplexCategory.δ (0 : Fin (m+2)) := by
    apply SSet.stdSimplex.{u}.map_injective
    rw [Functor.map_comp,Functor.map_comp,prolong_map]
    change SSet.stdSimplex.δ (0 : Fin (j+2)) ≫ _ =
      _ ≫ SSet.stdSimplex.δ (0 : Fin (m+2))
    rw [← prefixPointJoinStdIso_base,Category.assoc,Iso.hom_inv_id_assoc,
      ← Category.assoc,simplicialJoinInr_naturality,Category.assoc,prefixPointJoinStdIso_base]
  have q := congrArg (fun f => f.toOrderHom i) e
  change (prolong.{u} θ).toOrderHom (Fin.succAbove 0 i) = Fin.succAbove 0 (θ.toOrderHom i) at q
  simpa using q

variable {C : Type u} [SmallCategory C] (a : C)

theorem cones_h (s : LiftCell a m n) (θ : ⦋j⦌ ⟶ ⦋m⦌) :
    (cones a j n (((total a).map θ.op).app (op ⦋n⦌) s)).val =
      (cones a m n s).val.pull ⟨ord (prolong.{u} θ),.id n⟩ := by
  let X := diagram C
  let d := op ⦋n⦌
  let x := vertex C a
  let A := horizontalColumn X d
  let t : (simplicialJoinUnderLeft (Δ[0] : SSet.{u})).obj Δ[m] ⟶
      Under.mk (SSet.const (X := (Δ[0] : SSet.{u})) (Y := A) (vertexInColumn X x d)) := s
  change grids C (j+1) n
      (SSet.yonedaEquiv (X := A) ((prefixPointJoinStdIso j).inv ≫
        simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.stdSimplex.map θ) ≫ t.right)) =
    (grids C (m+1) n
      (SSet.yonedaEquiv (X := A) ((prefixPointJoinStdIso m).inv ≫ t.right))).pull _
  rw [← grids_h]
  apply congrArg (grids C (j+1) n)
  change _ = A.map (prolong.{u} θ).op (SSet.yonedaEquiv (X := A) _)
  rw [SSet.yonedaEquiv_naturality,prolong_map,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc]

theorem cones_v (s : LiftCell a m n) (θ : ⦋k⦌ ⟶ ⦋n⦌) :
    (cones a m k (((total a).obj (op ⦋m⦌)).map θ.op s)).val =
      (cones a m n s).val.pull ⟨.id (m+1),ord θ⟩ := by
  let X := diagram C
  let d := op ⦋n⦌
  let x := vertex C a
  let A := horizontalColumn X d
  let Y := horizontalColumn X (op ⦋k⦌)
  let t : (simplicialJoinUnderLeft (Δ[0] : SSet.{u})).obj Δ[m] ⟶
      Under.mk (SSet.const (X := (Δ[0] : SSet.{u})) (Y := A) (vertexInColumn X x d)) := s
  let b : A ⟶ Y := (transposeSimplicialSpace X).map θ.op
  change grids C (m+1) k
      (SSet.yonedaEquiv (X := Y) ((prefixPointJoinStdIso m).inv ≫ t.right ≫ b)) =
    (grids C (m+1) n
      (SSet.yonedaEquiv (X := A) ((prefixPointJoinStdIso m).inv ≫ t.right))).pull _
  rw [← grids_v,← Category.assoc,SSet.yonedaEquiv_comp]
  rfl

end
end RSTT.ClassifyingDiagram
