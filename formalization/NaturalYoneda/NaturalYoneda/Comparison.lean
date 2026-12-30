import NaturalYoneda.BiEvaluation
import NaturalYoneda.GrothCoefficient
import NaturalYoneda.GrothPoint
import NaturalYoneda.GrothUnit

/-!
# Agreement of the evaluation maps

The strict-slice route changes the source of a section before reading
the identity. The point route reads the composite point directly.
All comparisons here are equalities of simplicial maps.
-/

open CategoryTheory Limits MonoidalCategory
open LeanFormalizations.Quasicategories HigherToposTheory
open scoped Simplicial

namespace RSTT.BiEvaluation
open RSTT.Simplicial HorizontalSections
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

private theorem read_restriction {B C D E : SSet.{u}} (p : E ⟶ C) (f : B ⟶ C)
    (j : D ⟶ B) (i : Δ[0] ⟶ D) {d : D ⟶ C} (e : j ≫ f = d)
    {v : Δ[0] ⟶ C} (h : i ≫ d = v) (k : (i ≫ j) ≫ f = v) :
    sectionSpaceRestriction j p f ≫ eqToHom (congrArg (sectionSpace p) e) ≫
      pointSectionEvaluation p d i ≫
        eqToHom (congrArg (fun t : Δ[0] ⟶ C => pullback p t) h) =
    pointSectionEvaluation p f (i ≫ j) ≫
      eqToHom (congrArg (fun t : Δ[0] ⟶ C => pullback p t) k) := by
  subst d
  have r : sectionSpaceRestriction (i ≫ j) p f =
      sectionSpaceRestriction j p f ≫ sectionSpaceRestriction i p (j ≫ f) := by
    apply (sectionSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    refine Eq.trans ?_ (restriction_run p (j ≫ f) i (sectionSpaceRestriction j p f)).symm
    have a := restriction_run p f j (𝟙 _)
    have b := restriction_run p f (i ≫ j) (𝟙 _)
    rw [Category.id_comp] at a b
    rw [a, ← comp_whiskerRight_assoc]
    exact b
  rw [eqToHom_refl, Category.id_comp, pointSectionEvaluation, pointSectionEvaluation,
    r, Category.assoc, Category.assoc, Category.assoc]
  rfl

variable {A : SSet.{u}} (x : A _⦋0⦌)
  (F : SSet.uliftFunctor.{u+1,u}.obj A.op ⟶ spaces.{u})

/-- Evaluating the §8 action on the unit is a case of evaluation at a point. -/
theorem unit_eq_point : GrothUnit.evaluate x F = GrothPoint.yoneda x F := rfl

/-- The coefficient calculation lands in sections over a point. The point
section isomorphism and the projection equation identify the target fiber. -/
theorem coefficient_eq_point :
    GrothCoefficient.yonedaEvaluation x F ≫
      (pointSectionSpaceIso pointedSpacesProjection
        (GrothUnit.unitPoint x ≫ diagramSourceProjection pointedSpacesProjection
          (printedYonedaPresheaf x) ≫ F)).hom ≫
      eqToHom (congrArg (fun t : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u} =>
        pullback pointedSpacesProjection t) (GrothUnit.target x F)) =
      GrothPoint.yoneda x F := by
  rw [GrothCoefficient.yonedaEvaluation, GrothCoefficient.evaluate, Category.assoc,
    ← Category.assoc (sectionSpaceRestriction _ _ _)]
  rfl

/-- Evaluation via the strict slice agrees with evaluation on the very
same prism, with the source vertex expressed as a diagram. -/
theorem evaluate_eq_point :
    evaluate x F = asDiagram x F ≫ GrothPoint.yoneda x F := by
  have h := read_restriction pointedSpacesProjection
    (diagramSourceProjection pointedSpacesProjection (printedYonedaPresheaf x) ≫ F)
    (printedYonedaStrictToPullback x) (printedYonedaStrictIdentity x)
    (projection x F) (target x F) (GrothUnit.target x F)
  rw [evaluate, toSections, atIdentity, Category.assoc, Category.assoc, Category.assoc, h]
  rfl

/-- The map used in the pointwise computation is itself a weak equivalence. -/
theorem point_weak [A.Quasicategory] :
    simplicialGeometricWeakEquivalences (GrothPoint.yoneda x F) := by
  have e : simplicialGeometricWeakEquivalences (asDiagram x F) := by
    unfold asDiagram
    exact simplicialGeometricWeakEquivalences.of_isIso _
  apply simplicialGeometricWeakEquivalences.of_precomp (asDiagram x F) _ e
  rw [← evaluate_eq_point]
  exact weak x F

end
end RSTT.BiEvaluation
