import YonedaBridge.Axes
import RepresentableYoneda
import LeanFormalizations.CompleteSegalSpaces.CompleteSegalPullbacks
import LeanFormalizations.Quasicategories.RepresentableYonedaMapping

/-!
# Both evaluations take values in axes of the same fiber
The first variable indexes the domain of a transformation. Thus the mapping
spaces in the base have the reverse order of the representables.
-/

open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open HomotopicalAlgebra LeanFormalizations.CompleteSegalSpaces
open HigherToposTheory HigherToposTheory.WeakExponentialLimit.Dugger
open scoped Simplicial SSet.modelCategoryQuillen

namespace RSTT.YonedaBridge
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
variable {X Y Z : BisimplicialSet.{u}}

open RSTT.Simplicial.Split.Representable
open LeanFormalizations.Quasicategories

namespace Pair

variable (a b : Vertex X)
abbrev pt : vertexObject ⟶ X := covariantRepresentableIdentityMap X a ≫ rep a
abbrev M := pullback (rep b) (pt a)
abbrev π := pullback.snd (rep b) (pt a)

theorem left (h : IsSegalSpace X) : IsReedyLeftFibration (π a b) := by
  have p := isReedyLeftFibration_covariantRepresentableProjection h b
  have sq := IsPullback.of_hasPullback (rep b) (pt a)
  exact ⟨isReedyFibration_of_isPullback sq p.1, fun n =>
    (monomorphisms SSet).rlp.of_isPullback
      (isPullback_relativeHorizontalRestriction_of_isPullback sq _) (p.2 n)⟩

theorem fibrant (h : IsSegalSpace X) : IsReedyFibrant (M a b) :=
  (isReedyFibration_iff_isReedyFibrant_of_isTerminal vertexObjectIsTerminal _).mp (left a b h).1

theorem first_rlp (h : IsSegalSpace X) (n : ℕ) :
    (monomorphisms SSet).rlp ((M a b).map (Axes.first n)) := by
  let i := horizontalInitialVertex.{u} n
  let f := π a b
  let T := vertexObject.{u}
  let : IsIso (horizontalRestriction T i) :=
    isIso_of_isTerminal (vertexObjectIsTerminal.isTerminalObj (horizontalWeightedLimitFunctor Δ[n]) T)
      (vertexObjectIsTerminal.isTerminalObj (horizontalWeightedLimitFunctor Δ[0]) T) _
  let e : CategoryTheory.Arrow.mk (relativeHorizontalRestriction f i) ≅ CategoryTheory.Arrow.mk (horizontalRestriction (M a b) i) :=
    CategoryTheory.Arrow.isoMk (Iso.refl _)
      (asIso (pullback.fst (horizontalWeightedLimitMap f Δ[0]) (horizontalRestriction T i)))
      (by rw [Iso.refl_hom, Category.id_comp]; exact (relativeHorizontalRestriction_fst f i).symm)
  exact ((monomorphisms SSet).rlp.arrow_mk_iso_iff
    (e ≪≫ horizontalRestrictionStdSimplexArrowIso (M a b) (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0))).mp
      ((left a b h).2 n)

/-- The zero column computes the ordered matching fiber with its actual two endpoints. -/
def verticalFiber : Axes.objects (M a b) ≅ fiber a b :=
  let F := (CategoryTheory.evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌)
  let e := ((IsPullback.of_hasPullback (rep b) (pt a)).map F).isoPullback
  let k := pullback.map (F.map (rep b)) (F.map (pt a))
    ((rep b).app (op ⦋0⦌)) (SSet.const a : Δ[0] ⟶ _)
    (𝟙 _) verticalPointIso.inv (𝟙 _)
    (by rw [Category.comp_id,Category.id_comp];rfl)
    (by
      rw [Category.comp_id, ← covariantRepresentableIdentityMap_projection X a,
        verticalPoint, Iso.inv_hom_id_assoc]
      rfl)
  e ≪≫ asIso k

def ordered : Axes.objects (M a b) ≅ edges a b :=
  verticalFiber a b ≪≫ RSTT.Simplicial.Split.Representable.compare a b

local instance : PreservesLimits rowZero.{u} := verticallyDiscreteAdjRowZero.rightAdjoint_preservesLimits

abbrev Q (X : BisimplicialSet.{u}) := rowZero.obj X

theorem point_row (f : vertexObject.{u} ⟶ X) :
    SSet.yonedaEquiv (rowZero.map f) = vertexMapEquiv X f := by
  change _ = SSet.yonedaEquiv ((verticallyDiscreteAdjRowZero.homEquiv _ X) f)
  rw [Adjunction.homEquiv_apply]
  have he : verticallyDiscreteAdjRowZero.unit.app (Δ[0] : SSet.{u}) = 𝟙 (Δ[0] : SSet.{u}) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [he,Category.id_comp]

theorem point_column (f : vertexObject.{u} ⟶ X) :
    SSet.yonedaEquiv (verticalPoint f) = vertexMapEquiv X f := by
  let t := SSet.yonedaEquiv verticalPointIso.{u}.hom
  rw [verticalPoint,SSet.yonedaEquiv_comp,vertexMapEquiv_eq_app _ _ t]

theorem pt_row : rowZero.map (pt a) = (SSet.const (source a) : Δ[0] ⟶ Q X) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, source_eq]
  rw [point_row, ← point_column, pt, covariantRepresentableIdentityMap_projection, SSet.yonedaEquiv_const]

def leftFiber : rowZero.obj (M a b) ≅
    leftMappingSpace (X := Q X) (source b) (source a) :=
  let e := ((IsPullback.of_hasPullback (rep b) (pt a)).map rowZero).isoPullback
  e ≪≫ asIso (pullback.map (rowZero.map (rep b)) (rowZero.map (pt a))
    (joinExtensionsProjection (SSet.const (source b) : (Δ[0] : SSet.{u}) ⟶ Q X))
    (SSet.const (source a) : (Δ[0] : SSet.{u}) ⟶ Q X) (rowIso b).hom (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id,row_proj])
    (by rw [Category.comp_id, Category.id_comp,pt_row]))

abbrev common := Axes.diag (M a b)

def fromOrdered : edges a b ⟶ common a b :=
  (ordered a b).inv ≫ Axes.vertical (M a b)

def fromLeft : leftMappingSpace (X := Q X) (source b) (source a) ⟶ common a b :=
  (leftFiber a b).inv ≫ Axes.horizontal (M a b)

theorem fromOrdered_weak (h : IsSegalSpace X) :
    simplicialGeometricWeakEquivalences (fromOrdered a b) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _)
    (Axes.comparison (first_rlp a b h))

theorem fromLeft_weak (h : IsSegalSpace X) :
    simplicialGeometricWeakEquivalences (fromLeft a b) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _)
    (Axes.horizontal_weak (fibrant a b h))

end Pair
end
end RSTT.YonedaBridge
