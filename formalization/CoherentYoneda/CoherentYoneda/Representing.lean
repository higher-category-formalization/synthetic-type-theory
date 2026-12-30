import CoherentYoneda.Embedding

/-! Fixing a source recovers its strict point undercategory. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial

namespace RSTT.YonedaBridge
open Simplicial.SpaceBridge
open Simplicial.Split Simplicial.Split.Representable
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
open MonoidalClosed CartesianMonoidalCategory

theorem sliceValue {K X Y : SSet.{u}} (p : K ⊗ X ⟶ Y) (x : X _⦋0⦌) :
    (K.functionSpaceVertexEquiv Y).symm ((curry p).app _ x) =
      lift (𝟙 K) (SSet.const x) ≫ p := by
  let t := SemiCartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀.{u}
  change uncurry' (t.hom ≫ SSet.yonedaEquiv.symm ((curry p).app _ x) ≫ 𝟙 _) = _
  rw [Category.comp_id,← SSet.yonedaEquiv_symm_comp]
  unfold uncurry'
  rw [uncurry_natural_left,uncurry_natural_left,uncurry_curry,← Category.assoc,← Category.assoc]
  refine congrArg (· ≫ p) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · have tx : SSet.yonedaEquiv.symm x = SSet.const x := SSet.yonedaEquiv.injective
      ((Equiv.apply_symm_apply _ _).trans (SSet.yonedaEquiv_const x).symm)
    simp [tx]

namespace Fixed
variable {A : SSet.{u}} (x y : A _⦋0⦌)
abbrev atObject : U.obj A.op ⟶ pairBase A := lift (𝟙 _) (SSet.const (ULift.up x))

theorem value : printedYonedaPresheaf x = atObject x ≫ homDiagram A := by
  have h : homDiagram A = Functor.LaxMonoidal.μ U A.op A ≫ printedYonedaMap A := by
    rw [printedYonedaMap_eq_mappingSpaceDiagram]
    rfl
  rw [h]
  exact sliceValue (Functor.LaxMonoidal.μ U A.op A ≫ printedYonedaMap A) (ULift.up x)

abbrev strict := Over.mk (printedYonedaStrictProjection y)
abbrev actual := spec (printedYonedaPresheaf y)
def compare : strict y ⟶ actual y :=
  Over.homMk (printedYonedaStrictToPullback y) (printedYonedaStrictToPullback_projection y)

theorem left [A.Quasicategory] : leftFibrations (strict y).hom := by
  let : (U.obj A.op).Quasicategory := (quasicategory_ulift_iff _).mpr LeanFormalizations.Quasicategories.quasicategory_op
  exact (isLeftFibration_iff_leftFibrations _).mp (isLeftFibration_simplicialUndercategoryProjection _)
abbrev vertex := (SSet.const (printedYonedaEvaluationVertex x) : (Δ[0] : SSet.{u+1}) ⟶ _)
def top := pullback.fst (actual y).hom (vertex x) ≫
  pullback.fst pointedSpacesProjection (printedYonedaPresheaf y)

theorem paste : IsPullback (top x y) (pullback.snd (actual y).hom (vertex x))
    pointedSpacesProjection (SSet.const ((printedYonedaPresheaf y).app _ (printedYonedaEvaluationVertex x))) := by
  rw [← SSet.const_comp]
  exact (IsPullback.of_hasPullback (actual y).hom (vertex x)).paste_horiz (IsPullback.of_hasPullback _ _)

theorem compare_at :
    ((Over.pullback (vertex x)).map (compare y)).left ≫ (paste x y).isoPullback.hom =
      printedYonedaStrictTargetFiberComparison x y := by
  apply pullback.hom_ext
  · rw [Category.assoc, IsPullback.isoPullback_hom_fst, printedYonedaStrictTargetFiberComparison,
      pullback.lift_fst,top]
    simp only [Over.pullback_map_left, pullback.lift_fst_assoc]
    rfl
  · rw [Category.assoc, IsPullback.isoPullback_hom_snd, printedYonedaStrictTargetFiberComparison,
      pullback.lift_snd]
    exact Over.w _

theorem universal [A.Quasicategory] : Universal (compare y) := by
  intro T t
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mpr
  apply kanIso_pullback_of_leftFibrations_of_vertexFibers _ (left y) (spec_left _) _ t
  intro v
  obtain ⟨z,rfl⟩ : ∃ z : A _⦋0⦌, v = vertex z := by
    refine ⟨SSet.opObjEquiv (SSet.yonedaEquiv v).down,SSet.yonedaEquiv.injective ?_⟩
    rw [vertex,SSet.yonedaEquiv_const]
    rfl
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mp
  rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ (paste z y).isoPullback.hom,
    compare_at]
  exact printedYonedaStrictTargetFiberComparison_geometric _ _

def named : genericAt (atObject y ≫ names A) ≅ actual y :=
  (Over.pullbackComp (atObject y) (names A)).app (Over.mk family) ≪≫
    (Over.pullback (atObject y)).mapIso (Diagram.fiberIso (homDiagram A)) ≪≫
    ((Over.pullbackComp (atObject y) (homDiagram A)).app (Over.mk pointedSpacesProjection)).symm ≪≫
    eqToIso (congrArg spec (value y).symm)

theorem represents [A.Quasicategory] :
    Rel (strict y) (genericAt (atObject y ≫ names A)) :=
  Rel.trans ⟨compare y, universal y⟩ (.iso (named y).symm)

def valueAt := ((U.obj A.op).functionSpaceVertexEquiv spaces).symm
    ((embedding A).app _ (ULift.up y))

theorem realizes [A.Quasicategory] : Rel (strict y) (spec (valueAt y)) := by
  rw [valueAt,embedding,sliceValue]
  exact (represents y).trans (by
    change Rel _ (spec (atObject y ≫ names A ≫ decodeSpaces))
    rw [← Category.assoc]
    exact genericFamilyAt _)

end Fixed

end
end RSTT.YonedaBridge
