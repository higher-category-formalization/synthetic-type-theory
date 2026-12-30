import NaturalYoneda.Comparison
import NaturalYoneda.Recognition

/-!
# Natural in the presheaf

The element used to corepresent evaluation is the image of the actual
identity, over the chosen index, in the classified pullback. Restriction
of the universal comparison to each right mapping space is homotopic to
the evaluated action computed by proof transfer.
-/

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories HigherToposTheory
open scoped Simplicial

namespace RSTT.Corepresentation
open TwistedTransfer.Laws RSTT.Simplicial
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

section General

variable {B : SSet.{u+1}} (F G : B ⟶ spaces.{u}) (i : B _⦋0⦌)
  (u₀ : (Δ[0] : SSet.{u+1}) ⟶ pullback pointedSpacesProjection F)
  (hi : u₀ ≫ diagramSourceProjection pointedSpacesProjection F = SSet.const i)

/-- Evaluation of the constant family at the chosen index. -/
theorem at_index :
    SSet.const (X := Δ[0]) (B.functionSpaceVertexEquiv _ F) ≫ evalAtVertex i spaces =
      SSet.const (F.app (op ⦋0⦌) i) := by
  have e := uncurry_functionSpaceDiagramPoint F (Δ[0] : SSet.{u+1})
  simp only [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const] at e
  rw [comp_evalAtVertex, e, lift_fst_assoc, SSet.const_comp]

include hi in
theorem point_over :
    (u₀ ≫ pullback.fst pointedSpacesProjection F) ≫ pointedSpacesProjection =
      SSet.const (B.functionSpaceVertexEquiv _ F) ≫ evalAtVertex i spaces := by
  rw [Category.assoc, pullback.condition, ← Category.assoc, at_index]
  rw [diagramSourceProjection] at hi
  rw [hi, SSet.const_comp]

include hi in
/-- The endpoint map on presheaves produced by reading the action of a
transformation lifts the evaluation of the corresponding cylinder. -/
theorem point_motion :
    Motion pointedSpacesProjection
      (cylinderFamilyPrism (rightMappingSpaceCylinderInclusion (B.functionSpaceVertexEquiv _ F)
        (B.functionSpaceVertexEquiv _ G)) ≫ evalAtVertex i spaces)
      (startAt (u₀ ≫ pullback.fst pointedSpacesProjection F))
      (GrothPoint.evaluate F G i u₀ hi ≫ pullback.fst _ _) := by
  let p := pointedSpacesProjection.{u}
  let T := diagramRightMappingSpace F G
  let z : T ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from T
  let k : T ⟶ pullback p F ⊗ T := lift z (𝟙 T) ≫ u₀ ▷ T
  have h := TwistedTransfer.Laws.change k (motion p F G leftFibrations_pointedSpacesProjection (𝟙 T))
  have h₀ : k ≫ fst _ _ ≫ pullback.fst p F = startAt (u₀ ≫ pullback.fst p F) := by
    rfl
  have hk : k ≫ drop p F ▷ T = lift (SSet.const i) (𝟙 T) := by
    change u₀ ≫ drop p F = SSet.const i at hi
    unfold k
    rw [Category.assoc, ← MonoidalCategory.comp_whiskerRight, hi]
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  have ht : k ≫ endpoint p F G leftFibrations_pointedSpacesProjection (𝟙 T) =
      GrothPoint.evaluate F G i u₀ hi ≫ pullback.fst _ _ := by
    have ht := GrothPoint.family F G i u₀ hi (𝟙 T)
    rw [Category.id_comp] at ht
    rw [ht, endpoint, sectionMap, Category.id_comp]
    have h' := diagramRightMappingToSections_family p F G leftFibrations_pointedSpacesProjection (𝟙 T)
    rw [Category.id_comp] at h'
    rw [h', GrothPoint.terminalAt]
    have hz : z = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    simp only [k, hz, p, Category.assoc]
  rw [h₀, ht, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, hk] at h
  rw [comp_evalAtVertex]
  simp only [tested, MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight,
    Category.id_comp] at h
  exact h

end General

variable {A : SSet.{u}} (x : A _⦋0⦌)

abbrev fixed := SSet.functionSpaceVertexEquiv _ _ (printedYonedaPresheaf x)
abbrev evaluation := evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}
abbrev unitPoint := GrothPoint.identityPoint x ≫ pullback.fst pointedSpacesProjection _

def comparison : Match pointedSpacesProjection (evaluation x) (fixed x) (unitPoint x) :=
  Classical.choice (exists_match leftFibrations_pointedSpacesProjection
    (point_over _ _ _ (GrothPoint.identityPoint_over x)))

theorem component (G : (SSet.uliftFunctor.{u+1,u}).obj A.op ⟶ spaces.{u}) :
    Nonempty (SSet.Homotopy
      ((comparison x).component (SSet.functionSpaceVertexEquiv _ _ G)
        (at_index G (printedYonedaEvaluationVertex x))) (GrothPoint.yoneda x G)) :=
  (comparison x).agrees _ _ leftFibrations_pointedSpacesProjection
    (point_motion _ _ _ _ (GrothPoint.identityPoint_over x))

/-- The fixed-source part of the comparison is a **single map** of
left fibrations, a geometric weak equivalence on every vertex fiber. -/
theorem fiberwise [A.Quasicategory] (z : (Δ[0] : SSet.{u+1}) ⟶ printedPresheaves A) :
    simplicialGeometricWeakEquivalences ((Over.pullback z).map (comparison x).map).left := by
  obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.symm.surjective z
  rw [SSet.yonedaEquiv_symm_zero]
  obtain ⟨G, rfl⟩ := (SSet.functionSpaceVertexEquiv
    ((SSet.uliftFunctor.{u+1,u}).obj A.op) spaces.{u}).surjective v
  exact (comparison x).weak _ (at_index G (printedYonedaEvaluationVertex x))
    leftFibrations_pointedSpacesProjection
    (point_motion _ _ _ _ (GrothPoint.identityPoint_over x)) (BiEvaluation.point_weak x G)

/-- HTT 5.1.5.2, here deduced from the evaluated action on all presheaves. -/
theorem corepresentable [A.Quasicategory] :
    LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection
        (SSet.const (printedYonedaVertex x) : Δ[0] ⟶ printedPresheaves A)))
      (Over.mk (pullback.snd pointedSpacesProjection
        (evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}))) := by
  rw [printedYonedaPresheaf_asVertex]
  exact Relation.EqvGen.trans _ _ _ (under (fixed x))
    (LeftFibrationCovariantZigzag.of_vertexFibres (comparison x).map
      (leftFibrations_fixedSourceArrowsTarget _) (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        leftFibrations_pointedSpacesProjection) (fiberwise x))

end
end RSTT.Corepresentation
