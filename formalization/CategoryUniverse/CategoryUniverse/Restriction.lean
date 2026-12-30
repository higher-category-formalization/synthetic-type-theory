import LeanFormalizations.CompleteSegalSpaces.CompleteSegalCotensor
import LeanFormalizations.CompleteSegalSpaces.RowZeroCotensor
import LeanFormalizations.CompleteSegalSpaces.ReedyLiftIteration
import LeanFormalizations.CompleteSegalSpaces.HorizontalColumnCounit
import LeanFormalizations.CompleteSegalSpaces.RezkRestrictionTranspose
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct

/-! The native comparison on zero rows, directly from transposed
matching maps and the discrete counit. This uses the column argument
of HCFP RealizedRowZeroCounit and RowZeroLocalEquivalence. It avoids
the comparison with the coend defining coherent realization. -/
open CategoryTheory Functor Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open scoped Simplicial LeanFormalizations.CompleteSegalSpaces
namespace RSTT.CategoryUniverse
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
variable {X Y T : BisimplicialSet.{u}}

private theorem matching (h : IsCompleteSegalSpaceSpec Y) (n : ℕ) :
    SSet.categoricalFibrations (matchingMap (transposeSimplicialSpace Y) n) := by
  let A := transposeSimplicialSpace Y
  let i := (SSet.boundary.{u} n).ι
  let e : Arrow.mk (matchingMap A n) ≅ Arrow.mk (horizontalRestriction A i) :=
    Arrow.isoMk (horizontalWeightedLimitStdSimplex A n).symm (Iso.refl _) (Category.comp_id _).symm
  have : SSet.Quasicategory (horizontalWeightedLimit A ∂Δ[n]) :=
    quasicategory_transposeHorizontalWeightedLimit_of_isSegalSpace h.1 _
  exact (SSet.categoricalFibrations.arrow_mk_iso_iff e).mpr
    (SSet.categoricalFibrations_of_quasicategoryIsofibrations
      (((isCompleteSegalSpaceSpec_iff_transpose_isofibrations Y).mp h).2 i))

private theorem relative (h : IsCompleteSegalSpaceSpec Y) (n : ℕ)
    (t : IsTerminal T) (p : transposeSimplicialSpace Y ⟶ T) :
    SSet.categoricalFibrations (relativeMatchingMap p n) := by
  have : IsIso (matchingMap T n) := isIso_of_isTerminal
    (t.isTerminalObj ((evaluation SimplexCategoryᵒᵖ SSet).obj (op ⦋n⦌)) T)
    (t.isTerminalObj (horizontalWeightedLimitFunctor ∂Δ[n]) T) _
  let a := pullback.fst (horizontalWeightedLimitMap p ∂Δ[n]) (matchingMap T n)
  exact (SSet.categoricalFibrations.arrow_mk_iso_iff
    (Arrow.isoMk (Iso.refl _) (asIso a) (f:=Arrow.mk (relativeMatchingMap p n))
      (g:=Arrow.mk (matchingMap (transposeSimplicialSpace Y) n))
      (by exact (Category.id_comp _).trans (pullback.lift_fst _ _ _).symm))).mpr (matching h n)

open MonoidalCategory.Arrow in
theorem restrict_rlp (hx : IsReedyFibrant X) (hy : IsCompleteSegalSpaceSpec Y) :
    (monomorphisms SSet).rlp
      (rowZero.map ((pre (verticallyDiscreteAdjRowZero.counit.app X)).app Y)) := by
  intro A B j hj
  let i := verticallyDiscreteAdjRowZero.counit.app X
  apply (verticallyDiscreteAdjRowZero.hasLiftingProperty_iff j _).mp
  apply (PushoutProduct.hasLiftingProperty_mk_isTerminal_iff
    (f:=i) (g:=verticallyDiscrete.map j) (X:=Y) terminalIsTerminal).mp
  let S := (Functor.flipping (C:=SimplexCategoryᵒᵖ) (D:=SimplexCategoryᵒᵖ) (E:=Type u)).functor
  apply (S.hasLiftingProperty_iff_of_isEquivalence _ _).mp
  apply hasLiftingProperty_of_categoricalAnodyneExtensions_relativeMatching
  · intro n
    let H := horizontalColumnFunctor.{u} n
    let P := PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u}) i (verticallyDiscrete.map j)
    let Q : (curriedTensor SSet).PushoutObjObj (H.map i) (H.map (verticallyDiscrete.map j)) :=
      { pt := H.obj P.pt
        inl := H.map P.inl
        inr := H.map P.inr
        isPushout := H.map_isPushout P.isPushout
        ι := H.map P.ι
        inl_ι := (H.map_comp _ _).symm.trans (congrArg H.map P.inl_ι)
        inr_ι := (H.map_comp _ _).symm.trans (congrArg H.map P.inr_ι) }
    have ha := categoricalAnodyneExtensions_horizontalColumn_verticallyDiscreteCounit hx n
    have : Mono (H.map i) := ha.1
    have : Mono (H.map (verticallyDiscrete.map j)) := hj
    exact SSet.categoricalAnodyneExtensions_pushoutObjObjι Q (.inl ha.2)
  · exact fun n => relative hy n (terminalIsTerminal.isTerminalObj S _) _

def restrict (X Y : BisimplicialSet.{u}) :
    rowZero.obj ((ihom X).obj Y) ⟶ (ihom (rowZero.obj X)).obj (rowZero.obj Y) :=
  rowZero.map ((pre (verticallyDiscreteAdjRowZero.counit.app X)).app Y) ≫
    (rowZeroVerticallyDiscreteCotensorIso (rowZero.obj X)).hom.app Y

theorem restrict_equivalence (hx : IsReedyFibrant X) (hy : IsCompleteSegalSpaceSpec Y) :
    SSet.categoricalEquivalences (restrict X Y) :=
  SSet.categoricalEquivalences.comp_mem _ _
    (SSet.categoricalEquivalence_of_rlp_monomorphisms (restrict_rlp hx hy))
    (SSet.categoricalEquivalences.of_isIso _)

/-- An actual extension of any chosen comparison of zero rows. -/
theorem extendRow (hx : IsReedyFibrant X) (hy : IsCompleteSegalSpaceSpec Y)
    (f : rowZero.obj X ⟶ rowZero.obj Y) : ∃ g : X ⟶ Y, rowZero.map g = f := by
  let A := verticallyDiscreteAdjRowZero.{u}
  let i := A.counit.app X
  let p := Limits.terminal.from Y
  have : HasLiftingProperty i p := by
    let S := (Functor.flipping (C:=SimplexCategoryᵒᵖ) (D:=SimplexCategoryᵒᵖ) (E:=Type u)).functor
    apply (S.hasLiftingProperty_iff_of_isEquivalence _ _).mp
    apply hasLiftingProperty_of_categoricalAnodyneExtensions_relativeMatching
    · exact fun n => categoricalAnodyneExtensions_horizontalColumn_verticallyDiscreteCounit hx n
    · exact fun n => relative hy n (terminalIsTerminal.isTerminalObj S _) _
  let sq : CommSq ((A.homEquiv _ _).symm f) i p (Limits.terminal.from X) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  refine ⟨sq.lift,?_⟩
  have t := congrArg (A.homEquiv _ _) sq.fac_left
  rw [Equiv.apply_symm_apply,Adjunction.homEquiv_naturality_right,
      Adjunction.homEquiv_unit,show A.unit.app (rowZero.obj X) ≫ rowZero.map i = 𝟙 _ from
        A.right_triangle_components X] at t
  exact (Category.id_comp (rowZero.map sq.lift)).symm.trans t


end
end RSTT.CategoryUniverse
