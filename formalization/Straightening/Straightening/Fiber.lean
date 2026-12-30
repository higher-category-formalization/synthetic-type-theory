import Straightening.Strength
import Straightening.Bridge

/-!
# Evaluating a derived family at a specified vertex

At a vertex, the family factors through the component of the
original diagram family. Both surrounding comparisons are independent
of the map being evaluated.
-/

open CategoryTheory MonoidalCategory SSet HigherToposTheory
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck.Straightening

open MarkedSSet MarkedSimplicialPresheafDiagram

set_option backward.isDefEq.respectTransparency false

attribute [local instance] sharpSliceOrdinaryEnrichment sharpDiagramOrdinaryEnrichment

namespace Parameter

variable {S K L : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ B) (F G : MarkedSimplicialPresheafDiagram B)
    (s : Δ[0] ⟶ S)

/-- The source comparison carries the parameter into the value
before applying the right adjoint at the point. -/
def prepare (K : SSet.{u}) :
    (markedVertexFiber s).obj (sharpTensor K ((coherentMarkedUnstraighteningFunctor φ).obj F)) ⟶
      markedPointUnstraighteningFunctor.obj (F.value (vertexLabel φ s) ⊗ sharp.obj K) :=
  (markedVertexFiber s).map (strength φ F K) ≫
    (coherentMarkedUnstraighteningFiberIso φ s).hom.app (sharpDiagramTensor K F) ≫
    markedPointUnstraighteningFunctor.map
      ((sharpDiagramTensorValueIso K F (vertexLabel φ s)).hom ≫ (β_ _ _).hom)

theorem component_eval (a : K ⟶ diagramSharpMap F G) (x : B) :
    component (diagramSharpMapHomEquiv F G K a) x =
      ((sharpDiagramTensorValueIso K F x).hom ≫ (β_ _ _).hom) ≫
        sharpMapHomEquiv (F.value x) (G.value x) K (a ≫ diagramSharpMapProj F G x) := by
  apply MarkedSSet.hom_ext
  rw [diagramSharpMapHomEquiv_component]
  rfl

theorem fiber_factor (a : K ⟶ diagramSharpMap F G) :
    (markedVertexFiber s).map
      (sharpTensorHomEquiv K ((coherentMarkedUnstraighteningFunctor φ).obj F)
        ((coherentMarkedUnstraighteningFunctor φ).obj G)
        (a ≫ enriched φ F G)) =
      prepare φ F s K ≫
        markedPointUnstraighteningFunctor.map
          (sharpMapHomEquiv (F.value (vertexLabel φ s)) (G.value (vertexLabel φ s)) K
            (a ≫ diagramSharpMapProj F G (vertexLabel φ s))) ≫
        (coherentMarkedUnstraighteningFiberIso φ s).inv.app G := by
  let f := diagramSharpMapHomEquiv F G K a
  let α := coherentMarkedUnstraighteningFiberIso φ s
  have h := α.hom.naturality f
  change (markedVertexFiber s).map ((coherentMarkedUnstraighteningFunctor φ).map f) ≫
      α.hom.app G = α.hom.app (sharpDiagramTensor K F) ≫
        markedPointUnstraighteningFunctor.map (component f (vertexLabel φ s)) at h
  unfold f at h
  rw [component_eval, Functor.map_comp] at h
  rw [factor, Functor.map_comp, prepare]
  simp only [Category.assoc]
  congr 1
  have hG := (Iso.eq_comp_inv (α.app G)).2 h
  simp only [Category.assoc] at hG
  exact hG

private theorem value_natural (x : B) (k : K ⟶ L) :
    component (sharpDiagramTensorMap k (𝟙 F)) x ≫
      (sharpDiagramTensorValueIso L F x).hom ≫ (β_ _ _).hom =
    ((sharpDiagramTensorValueIso K F x).hom ≫ (β_ _ _).hom) ≫
      F.value x ◁ sharp.map k := by
  have h : component (𝟙 F) x = 𝟙 _ := (evaluateAt x).map_id F
  apply MarkedSSet.hom_ext
  rw [comp_hom,sharpDiagramTensorMap_component,h, id_hom]
  rfl

theorem prepare_natural (k : K ⟶ L) :
    (markedVertexFiber s).map
        (((sharpTensorBifunctor S).map k).app ((coherentMarkedUnstraighteningFunctor φ).obj F)) ≫
      prepare φ F s L =
    prepare φ F s K ≫ markedPointUnstraighteningFunctor.map
      (F.value (vertexLabel φ s) ◁ sharp.map k) := by
  let α := coherentMarkedUnstraighteningFiberIso φ s
  let t := sharpDiagramTensorMap k (𝟙 F)
  have h := α.hom.naturality t
  change (markedVertexFiber s).map ((coherentMarkedUnstraighteningFunctor φ).map t) ≫
      α.hom.app (sharpDiagramTensor L F) = α.hom.app (sharpDiagramTensor K F) ≫
        markedPointUnstraighteningFunctor.map (component t (vertexLabel φ s)) at h
  unfold α t at h
  rw [prepare, prepare, ← Category.assoc, ← Functor.map_comp,
    strength_natural, Functor.map_comp, Category.assoc]
  erw [reassoc_of% h, ← Functor.map_comp, value_natural, markedPointUnstraighteningFunctor.map_comp]
  simp only [Category.assoc]

end Parameter
end RSTT.Grothendieck.Straightening
