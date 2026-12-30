import Straightening.Fiber
import Straightening.Canonical

/-! Evaluation of the transferred derived Hom at a vertex of the opposite base. -/

open CategoryTheory MonoidalCategory SSet HigherToposTheory
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck.Straightening

open MarkedSSet MarkedSimplicialPresheafDiagram

set_option backward.isDefEq.respectTransparency false

attribute [local instance] sharpSliceOrdinaryEnrichment sharpDiagramOrdinaryEnrichment

namespace Canonical

open Enriched

attribute [local instance] sliceModel diagramModel

variable {B X Y K L : SSet.{u+1}} {p : X ⟶ B} {q : Y ⟶ B}
    {F G : B ⟶ catInfinity.{u}} (c : Comparison p F) (d : Comparison q G)
    (s : Δ[0] ⟶ B.op)

abbrev labelAt (s : Δ[0] ⟶ B.op) := vertexLabel (𝟙 (Label B.op)) s

abbrev valueAt (F : B ⟶ catInfinity.{u}) (s : Δ[0] ⟶ B.op) :=
  (representative F).obj.value (labelAt s)

def intoValue (K : SSet.{u+1}) :
    (markedVertexFiber s).obj (sharpTensor K (source p c.fib)) ⟶
      markedPointUnstraighteningFunctor.obj (valueAt F s ⊗ sharp.obj K) :=
  (markedVertexFiber s).map
      (((sharpTensorBifunctor B.op).obj K).map (c.toDiagram ≫ (resolution F).fromSlice)) ≫
    Parameter.prepare (𝟙 (Label B.op)) (representative F).obj s K

def fromValue :
    markedPointUnstraighteningFunctor.obj (valueAt G s) ⟶
      (markedVertexFiber s).obj (source q d.fib) :=
  (coherentMarkedUnstraighteningFiberIso (𝟙 (Label B.op)) s).inv.app (representative G).obj ≫
    (markedVertexFiber s).map ((resolution G).toSlice ≫ d.fromDiagram)

theorem intoValue_natural (k : K ⟶ L) :
    (markedVertexFiber s).map (((sharpTensorBifunctor B.op).map k).app (source p c.fib)) ≫
      intoValue c s L =
    intoValue c s K ≫ markedPointUnstraighteningFunctor.map (valueAt F s ◁ sharp.map k) := by
  rw [intoValue, intoValue, ← Category.assoc, ← Functor.map_comp,
    ← NatTrans.naturality, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun t ↦
    (markedVertexFiber s).map
      (((sharpTensorBifunctor B.op).obj K).map (c.toDiagram ≫ (resolution F).fromSlice)) ≫ t)
    (Parameter.prepare_natural (𝟙 (Label B.op)) (representative F).obj s k)

private theorem resolved_fiber {S K : SSet.{u}} (s : Δ[0] ⟶ S)
    (F G : HomotopicalAlgebra.BifibrantObject (Diagrams S))
    (a : K ⟶ diagramSharpMap F.obj G.obj) :
    (markedVertexFiber s).map
      (sharpTensorHomEquiv K (Image F) (Image G)
        (a ≫ (unstraightening S).map F.obj G.obj)) =
      Parameter.prepare (𝟙 (Label S)) F.obj s K ≫
        markedPointUnstraighteningFunctor.map
          (sharpMapHomEquiv (F.obj.value (vertexLabel (𝟙 (Label S)) s))
            (G.obj.value (vertexLabel (𝟙 (Label S)) s)) K
            (a ≫ diagramSharpMapProj F.obj G.obj (vertexLabel (𝟙 (Label S)) s))) ≫
        (coherentMarkedUnstraighteningFiberIso (𝟙 (Label S)) s).inv.app G.obj :=
  Parameter.fiber_factor (𝟙 (Label S)) F.obj G.obj s a

/-- The family after transfer to the input projections is computed
on the fiber by the actual s-component of the derived family. -/
theorem inputMapping_fiber
    (a : K ⟶ diagramSharpMap (representative F).obj (representative G).obj) :
    (markedVertexFiber s).map
      (sharpTensorHomEquiv K (source p c.fib) (source q d.fib) (a ≫ inputMapping c d)) =
    intoValue c s K ≫
      markedPointUnstraighteningFunctor.map
        (sharpMapHomEquiv (valueAt F s) (valueAt G s) K
          (a ≫ diagramSharpMapProj (representative F).obj (representative G).obj (labelAt s))) ≫
      fromValue d s := by
  rw [inputMapping_family, (markedVertexFiber s).map_comp,
    (markedVertexFiber s).map_comp _ ((resolution G).toSlice ≫ d.fromDiagram), resolved_fiber]
  unfold intoValue fromValue
  simp only [Category.assoc]
  rfl

/-- Families agreeing at this object can differ elsewhere. Their
transfers still have identical restrictions to the given fiber. -/
theorem inputMapping_fiber_ext
    {a b : K ⟶ diagramSharpMap (representative F).obj (representative G).obj}
    (h : a ≫ diagramSharpMapProj _ _ (labelAt s) = b ≫ diagramSharpMapProj _ _ (labelAt s)) :
    (markedVertexFiber s).map
      (sharpTensorHomEquiv K (source p c.fib) (source q d.fib) (a ≫ inputMapping c d)) =
    (markedVertexFiber s).map
      (sharpTensorHomEquiv K (source p c.fib) (source q d.fib) (b ≫ inputMapping c d)) := by
  rw [inputMapping_fiber, inputMapping_fiber, h]

end Canonical
end RSTT.Grothendieck.Straightening
