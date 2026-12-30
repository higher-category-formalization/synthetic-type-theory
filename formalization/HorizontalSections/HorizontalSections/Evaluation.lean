import HorizontalSections.Restrict

/-! Apply the comparison to the actual point of a representable, using
the transferred evaluation from §9. -/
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
open Simplicial.SpaceBridge Simplicial.Split Simplicial.Split.Representable
variable {E X : BisimplicialSet.{u}}

theorem terminal_ev (E : BisimplicialSet.{u}) :
    IsIso (evaluationAtPoint (𝟙 vertexObject) E) := by
  let t := vertexObjectIsTerminal.{u}
  let e := evaluationAtPoint (𝟙 vertexObject) E
  refine ⟨curry (snd vertexObject E),?_,?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,whiskerLeft_snd,uncurry_id_eq_ev]
    unfold evaluationAtPoint
    rw [← Category.assoc]
    have h : snd vertexObject ((ihom vertexObject).obj E) ≫
        lift (t.from _ ≫ 𝟙 vertexObject) (𝟙 _) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact t.hom_ext _ _
      · simp
    rw [h,Category.id_comp]
  · unfold evaluationAtPoint
    let k := curry (snd vertexObject E)
    have u : k ≫ lift (t.from _ ≫ 𝟙 vertexObject) (𝟙 _) =
        lift (t.from E) (𝟙 E) ≫ vertexObject ◁ k := by
      apply CartesianMonoidalCategory.hom_ext
      · exact t.hom_ext _ _
      · simp
    rw [← Category.assoc,u,Category.assoc,← uncurry_eq]
    unfold k
    rw [uncurry_curry,lift_snd]

theorem terminal_sections (p : E ⟶ X) (f : vertexObject ⟶ X) :
    IsIso (verticalSlicePointEvaluation p f (𝟙 _)) := by
  let e := evaluationAtPoint (𝟙 vertexObject) E
  let d := evaluationAtPoint (𝟙 vertexObject) X
  have : IsIso e := terminal_ev E
  have : IsIso d := terminal_ev X
  have h : e ≫ p = (ihom vertexObject).map p ≫ d := by
    unfold e d evaluationAtPoint
    rw [Category.assoc,← ihom.ev_naturality,← Category.assoc,← Category.assoc]
    apply congrArg (· ≫ _)
    apply CartesianMonoidalCategory.hom_ext
    · exact vertexObjectIsTerminal.hom_ext _ _
    · simp
  have a : 𝟙 (Δ[0] : SSet) ≫ verticalPoint (𝟙 vertexObject ≫ f) =
      verticalDiagramPoint f ≫ d.app (op ⦋0⦌) := by
    rw [Category.id_comp]
    unfold verticalDiagramPoint d
    rw [verticalPoint_comp,diagramMapPoint_evaluationAtPoint]
  exact show IsIso (pullback.map _ _ _ _ (e.app (op ⦋0⦌)) (𝟙 _) (d.app (op ⦋0⦌))
    (NatTrans.congr_app h.symm (op ⦋0⦌)) a.symm) from by infer_instance

theorem evaluated {p : E ⟶ X} (hx : IsCompleteSegalSpaceSpec X) (hp : IsReedyLeftFibration p)
    (a : Vertex X) : W (restriction (covariantRepresentableIdentityMap X a) p (rep a)) := by
  let i := covariantRepresentableIdentityMap X a
  have h := External.Native.yonedaWeak hx hp a
  have t : W (verticalSlicePointEvaluation p (rep a) i) := by
    unfold covariantYonedaEvaluation at h
    exact simplicialGeometricWeakEquivalences.of_postcomp _ _
      (simplicialGeometricWeakEquivalences.of_isIso _) h
  let e := verticalSlicePointEvaluation p (i ≫ rep a) (𝟙 vertexObject)
  have : IsIso e := terminal_sections _ _
  have s : restriction i p (rep a) ≫ e = verticalSlicePointEvaluation p (rep a) i := by
    apply pullback.hom_ext _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc]
    exact restriction_evaluation_fst i p (rep a) (𝟙 _)
  exact simplicialGeometricWeakEquivalences.of_postcomp _ e
    (simplicialGeometricWeakEquivalences.of_isIso _) (by rw [s]; exact t)

variable {B L : SSet.{u}} [B.Quasicategory] {p : L ⟶ B}

theorem row_weak (hp : leftFibrations p) (a : Vertex (N.obj B)) :
    W (sectionSpaceRestriction (rowZero.map (covariantRepresentableIdentityMap (N.obj B) a)) p
      (rowZero.map (rep a) ≫ coherentNerveCompRowZeroIso.hom.app B)) := by
  have hx : IsCompleteSegalSpaceSpec (N.obj B) := coherentNerve_completeSegal_conditions_of_quasicategory B
  have h := Nerve.coherent_left hp
  exact horizontal hp h hx.1
    (isReedyFibrant_of_isReedyFibration (isReedyLeftFibration_covariantRepresentableProjection hx.1 a).1 hx.1.1)
    ((isReedyFibration_iff_isReedyFibrant_of_isTerminal vertexObjectIsTerminal (𝟙 _)).mp
      (isReedyFibration_of_isIso _)) _ _ (evaluated hx h a)

end
end RSTT.HorizontalSections
