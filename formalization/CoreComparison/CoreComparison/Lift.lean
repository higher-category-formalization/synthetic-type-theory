import SpaceBridge.Extension
import GroupoidAxes.Restriction
import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidCore

/-! Use the vertical matching tests for complete Segal spaces to lift a
map of zero rows. The same argument works with a vertical parameter. -/
open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite
open LeanFormalizations.Quasicategories LeanFormalizations.CompleteSegalSpaces
open HigherToposTheory
open RSTT.RezkComparison.GroupoidAxes RSTT.YonedaBridge
open scoped Simplicial LeanFormalizations.CompleteSegalSpaces

namespace RSTT.FlatComparison
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
variable {X Y Z : BisimplicialSet.{u}}

theorem extend {i : X ⟶ Y}
    (hi : ∀ n, SSet.categoricalAnodyneExtensions ((horizontalColumnFunctor n).map i))
    (h : IsCompleteSegalSpaceSpec Z) (a : X ⟶ Z) : ∃ b : Y ⟶ Z, i ≫ b = a := by
  have lift : HasLiftingProperty i (terminal.from Z) := by
    let F := (Functor.flipping (C := SimplexCategoryᵒᵖ) (D := SimplexCategoryᵒᵖ)
      (E := Type u)).functor
    apply (F.hasLiftingProperty_iff_of_isEquivalence _ _).mp
    apply hasLiftingProperty_of_categoricalAnodyneExtensions_relativeMatching hi
    intro n
    let T := F.obj (⊤_ BisimplicialSet.{u})
    let e := terminalIsTerminal.isTerminalObj F _
    let : IsIso (matchingMap T n) := isIso_of_isTerminal
      (e.isTerminalObj ((evaluation SimplexCategoryᵒᵖ SSet).obj (op ⦋n⦌)) T)
      (e.isTerminalObj (horizontalWeightedLimitFunctor ∂Δ[n]) T) _
    let p := F.map (terminal.from Z)
    let π := pullback.fst (horizontalWeightedLimitMap p ∂Δ[n]) (matchingMap T n)
    let W := F.obj Z
    let w : CategoryTheory.Arrow.mk (relativeMatchingMap p n) ≅
        CategoryTheory.Arrow.mk (horizontalRestriction W (SSet.boundary n).ι) :=
      CategoryTheory.Arrow.isoMk (horizontalWeightedLimitStdSimplex W n).symm (asIso π)
        (by change _ = relativeMatchingMap p n ≫ π
            unfold π; rw [relativeMatchingMap,pullback.lift_fst]; rfl)
    apply (SSet.categoricalFibrations.arrow_mk_iso_iff w).mpr
    have : SSet.Quasicategory (horizontalWeightedLimit W (∂Δ[n] : SSet.{u})) :=
      quasicategory_transposeHorizontalWeightedLimit_of_isSegalSpace h.1 _
    exact SSet.categoricalFibrations_of_quasicategoryIsofibrations
      (((isCompleteSegalSpaceSpec_iff_transpose_isofibrations Z).mp h).2 (SSet.boundary n).ι)
  have sq : CommSq a i (terminal.from Z) (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
  have := lift.sq_hasLift sq
  exact ⟨sq.lift,sq.fac_left⟩

theorem full (hx : IsReedyFibrant X) (hy : IsCompleteSegalSpaceSpec Y)
    (r : rowZero.obj X ⟶ rowZero.obj Y) : ∃ f : X ⟶ Y, rowZero.map f = r := by
  let D := verticallyDiscreteAdjRowZero.{u}
  obtain ⟨f,h⟩ := extend (categoricalAnodyneExtensions_horizontalColumn_verticallyDiscreteCounit hx)
    hy ((D.homEquiv _ _).symm r)
  refine ⟨f,(D.homEquiv _ _).symm.injective ?_⟩
  exact (D.counit_naturality f).trans h

end
end RSTT.FlatComparison
