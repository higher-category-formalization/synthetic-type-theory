import HorizontalSections.Bridge

/-! Reflection through the two axes of the coherent nerve of a space. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.HorizontalSections
open YonedaBridge
open ReedySliceRestriction
open CartesianMonoidalCategory MonoidalClosed
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500
open WeakExponentialLimit.Dugger
open Simplicial.SpaceBridge
variable {D T E B : SSet.{u}}

theorem reflect {S T : SSet.{u}} [S.KanComplex] [T.KanComplex] (g : S ⟶ T)
    (h : W ((N.map g).app (op ⦋0⦌))) : W g := by
  let w := simplicialGeometricWeakEquivalences.{u}
  have u : W (bisimplicialDiagonal.map (N.map g)) := by
    apply w.of_precomp (Axes.vertical (N.obj S)) _ (Pair.groupoid S).2
    rw [Axes.vertical_natural]
    exact w.comp_mem _ _ h (Pair.groupoid T).2
  have v : W (rowZero.map (N.map g)) := by
    apply w.of_postcomp _ (Axes.horizontal (N.obj T)) (Axes.horizontal_weak (Pair.groupoid T).1)
    rw [← Axes.horizontal_natural]
    exact w.comp_mem _ _ (Axes.horizontal_weak (Pair.groupoid S).1) u
  apply w.of_precomp (coherentNerveCompRowZeroIso.hom.app S) _ (w.of_isIso _)
  exact (coherentNerveCompRowZeroIso.hom.naturality g) ▸
    w.comp_mem (rowZero.map (N.map g)) (coherentNerveCompRowZeroIso.hom.app T) v (w.of_isIso _)

theorem sections {p : E ⟶ B} (hp : leftFibrations p) (r : V.obj D ⟶ N.obj B) (i : T ⟶ D)
    (h : W (restriction (V.map i) (N.map p) r)) : W (sectionSpaceRestriction i p (row r)) := by
  let := kanComplex_sectionSpace_left hp (row r)
  let := kanComplex_sectionSpace_left hp (i ≫ row r)
  apply reflect
  apply simplicialGeometricWeakEquivalences.of_precomp (compare p r).hom _
    (simplicialGeometricWeakEquivalences.of_isIso _)
  exact (restrict p r i) ▸ simplicialGeometricWeakEquivalences.comp_mem _ _ h
    (simplicialGeometricWeakEquivalences.of_isIso (compare p (V.map i ≫ r)).hom)

end
end RSTT.HorizontalSections
