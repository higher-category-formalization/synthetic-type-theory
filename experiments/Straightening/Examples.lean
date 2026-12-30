import Straightening

/-!
# Using straightening on marked projections

Keep track of the actual comparison maps when passing through the projective
replacement, evaluating a family of derived maps, and changing the base.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace RSTT.Grothendieck.Straightening.Examples

open MarkedSSet

set_option backward.isDefEq.respectTransparency false

attribute [local instance] sharpSliceOrdinaryEnrichment
attribute [local instance] MarkedSimplicialPresheafDiagram.sharpDiagramOrdinaryEnrichment
attribute [local instance] Enriched.sliceModel Enriched.diagramModel

/-- Starting at a small projection, go all the way to the unstraightening
of the replacement and return. The middle pair cancels strictly, leaving
the original strong homotopy over the lifted opposite base. -/
example {S E : SSet.{u}} (p : E ⟶ S) (hp : IsCocartesianFibration p) :
    ∃ c : Comparison (lift.map p) (straighten p hp),
      let r := Canonical.resolution (straighten p hp)
      StronglyHomotopic ((c.toDiagram ≫ r.fromSlice) ≫ (r.toSlice ≫ c.fromDiagram)) (𝟙 _) ∧
      StronglyHomotopic (c.fromDiagram ≫ c.toDiagram) (𝟙 _) ∧
      r.fromSlice ≫ r.toSlice = 𝟙 _ ∧
      StronglyHomotopic (r.toSlice ≫ r.fromSlice) (𝟙 _) := by
  let c := Straightening.compare p hp
  let r := Canonical.resolution (straighten p hp)
  have h : r.fromSlice ≫ r.toSlice = 𝟙 _ := Canonical.resolution_section (straighten p hp)
  refine ⟨c, ?_, c.onDiagram, h, Canonical.resolution_retraction (straighten p hp)⟩
  rw [Category.assoc, ← Category.assoc r.fromSlice, h, Category.id_comp]
  exact c.onSource

variable {B X Y : SSet.{u+1}} {p : X ⟶ B} {q : Y ⟶ B} {F G : B ⟶ catInfinity.{u}}

/-- Evaluate an arbitrary family in the derived Hom of the two diagrams.
The resulting map out of the sharp tensor uses the chosen section at
the source and the projection at the target. The equality is in the slice. -/
example (c : Comparison p F) (d : Comparison q G) {K : SSet.{u+1}}
    (a : K ⟶ MarkedSimplicialPresheafDiagram.diagramSharpMap
      (Canonical.representative F).obj (Canonical.representative G).obj) :
    sharpTensorHomEquiv K (source p c.fib) (source q d.fib)
        (a ≫ Canonical.inputMapping c d) =
      ((sharpTensorBifunctor B.op).obj K).map (c.toDiagram ≫ (Canonical.resolution F).fromSlice) ≫
        sharpTensorHomEquiv K (Enriched.Image (Canonical.resolution F).diagram)
          (Enriched.Image (Canonical.resolution G).diagram)
          (a ≫ (Enriched.unstraightening B.op).map
            (Canonical.resolution F).diagram.obj (Canonical.resolution G).diagram.obj) ≫
        (Canonical.resolution G).toSlice ≫ d.fromDiagram :=
  Canonical.inputMapping_family c d a

/-- Choose one classifier using the size of the original fibers. Every
restriction of that same total-space comparison is an equivalence. After
reindexing, compare derived maps into any other classified family, first
on the input projections and then on their Grothendieck constructions. -/
example (hp : IsCocartesianFibration p)
    (small : ∀ s : (Δ[0] : SSet.{u+1}) ⟶ B,
      IsEssentiallySmallQuasicategory.{u} (pullback p s)) :
    ∃ (F : B ⟶ catInfinity.{u}) (c : Comparison p F),
      ∀ {D : SSet.{u+1}} (t : D ⟶ B),
        SimplicialMap.IsCategoricalEquivalence (baseChangeMap c.over t) ∧
        ∃ e : Comparison (pullback.snd p t) (t ≫ F),
          ∀ {Z : SSet.{u+1}} {r : Z ⟶ D} {H : D ⟶ catInfinity.{u}} (d : Comparison r H),
            simplicialGeometricWeakEquivalences (Canonical.inputMapping e d ≫ e.mapping d) := by
  obtain ⟨F, ⟨c⟩⟩ := (exists_comparison_iff hp).mpr small
  refine ⟨F, c, ?_⟩
  intro D t
  obtain ⟨e⟩ := c.baseChange (IsPullback.of_hasPullback p t)
  refine ⟨c.restrict_categorical t, e, ?_⟩
  intro Z r H d
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (Canonical.inputMapping_weak e d) (e.mapping_weak d)

open MarkedSimplicialPresheafDiagram Canonical in
/-- Only require agreement after restricting the parameter and
projecting to one component. Transfer to the two input projections
already agrees on this part of the marked fiber. -/
example (c : Comparison p F) (d : Comparison q G) (s : Δ[0] ⟶ B.op)
    {L K : SSet.{u+1}} (k : L ⟶ K)
    (a : K ⟶ diagramSharpMap (representative F).obj (representative G).obj)
    (b : L ⟶ diagramSharpMap (representative F).obj (representative G).obj)
    (h : (k ≫ a) ≫ diagramSharpMapProj _ _ (labelAt s) =
      b ≫ diagramSharpMapProj _ _ (labelAt s)) :
    (markedVertexFiber s).map (((sharpTensorBifunctor B.op).map k).app (source p c.fib)) ≫
      (markedVertexFiber s).map
        (sharpTensorHomEquiv K (source p c.fib) (source q d.fib) (a ≫ inputMapping c d)) =
    (markedVertexFiber s).map
      (sharpTensorHomEquiv L (source p c.fib) (source q d.fib) (b ≫ inputMapping c d)) := by
  rw [← Functor.map_comp, ← sharpTensorHomEquiv_comp_parameter, ← Category.assoc k]
  exact inputMapping_fiber_ext c d s h

section Functorial

variable {S T R : SSet.{u}} (t : T ⟶ S)

attribute [local instance] cocart_quasicategory funCat_quasicategory

/-- Pull back the actual marked object of the functor. Its projection
is classified by the restriction of the original input diagram. -/
example (D : lift.obj S ⟶ catInfinity.{u}) :
    ClassifiesCartesianFibration (projection S (result S D)) (Diagram.code D) ∧
    ClassifiesCartesianFibration
      (projection T ((markedPullback t).app (op ⦋0⦌) (result S D)))
      (Diagram.code (lift.map t ≫ D)) := by
  have h : AreHomotopic (straightened (result S D)) D := by
    rw [AreHomotopic, straightened, Equiv.symm_apply_apply]
    exact (straightening_equivalence S).1.nonempty_vertex_iso _
  exact ⟨result_classifies S D, (markedPullback_classifies t (result S D)).of_areHomotopic
    (code_homotopic.mpr (h.comp_left (lift.map t)))⟩

/-- Restrict a whole K-shaped family of unstraightenings twice by actual
marked pullback. A single restriction before unstraightening gives
a naturally equivalent family. -/
example {K : SSet.{u+1}} (D : K ⟶ FunCat S) (r : R ⟶ T) :
    AreHomotopic ((D ≫ unstraightenFunctor S) ≫ markedPullback t ≫ markedPullback r)
      (D ≫ restrict (r ≫ t) ≫ unstraightenFunctor R) := by
  refine ((markedPullback_comp t r).comp_left (D ≫ unstraightenFunctor S)).trans ?_
  rw [Category.assoc]
  exact (marked_unstraighten (r ≫ t)).comp_left D

end Functorial

end RSTT.Grothendieck.Straightening.Examples
