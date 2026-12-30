import Straightening.Mapping
import Straightening.Enriched

/-!
# Comparing enriched representatives with classified projections

Every naturally marked projection has a bifibrant enriched diagram
whose unstraightening is equivalent over the base to that projection.
The map on Hom spaces is the enriched map followed by ordinary
composition in the slice. The diagram representing a projection here
comes from the model category comparison. Identifying its coherent nerve
with the chosen functor to Cat∞ needs a separate strictification theorem.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck.Straightening

open Construction Diagram

open HomotopicalAlgebra MarkedSSet

namespace Enriched

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory sharpSliceOrdinaryEnrichment
attribute [local instance] MarkedSimplicialPresheafDiagram.sharpDiagramOrdinaryEnrichment
attribute [local instance] sliceModel diagramModel

variable {S : SSet.{u}}

abbrev Image (Q : BifibrantObject (Diagrams S)) :=
  (unstraightening S).obj Q.obj

theorem image_fibrant (Q : BifibrantObject (Diagrams S)) :
    IsCartesianFibrant (Image Q) := by
  have h : IsFibrant (Image Q) := (adjunction S).isFibrant_obj Q.obj
  rw [isFibrant_iff, fibration_iff, ← trivialCofibrations_rlp, trivialCofibrations,
    (models S).sliceCof, (models S).sliceWeak] at h
  intro X Y i hi hw f
  let sq : CommSq f i (terminal.from (Image Q)) (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
  obtain ⟨g⟩ := ((h i ⟨hi, hw⟩).sq_hasLift sq).exists_lift
  exact ⟨g.l, g.fac_left⟩

abbrev loc (S : SSet.{u}) := (weakEquivalences (MarkedSSetOver S)).Q

/-- A representative by a projectively bifibrant marked diagram. -/
structure Resolution (A : MarkedSSetOver S) where
  diagram : BifibrantObject (Diagrams S)
  toSlice : Image diagram ⟶ A
  fromSlice : A ⟶ Image diagram
  left : (loc S).map toSlice ≫ (loc S).map fromSlice = 𝟙 _
  right : (loc S).map fromSlice ≫ (loc S).map toSlice = 𝟙 _

theorem exists_resolution (A : MarkedSSetOver S) (hA : IsCartesianFibrant A) :
    Nonempty (Resolution A) := by
  have hC : IsCofibrant A := isCofibrant_markedSSetOver S (models S).sliceCof A
  have hF : IsFibrant A := slice_fibrant (models S).sliceCof (models S).sliceWeak hA
  obtain ⟨Q, ⟨e⟩⟩ := (enriched_equivalence S).2 ⟨A, hC, hF⟩
  have hY : IsFibrant (Image Q) := (adjunction S).isFibrant_obj Q.obj
  have hX : IsCofibrant (Image Q) := isCofibrant_markedSSetOver S (models S).sliceCof _
  obtain ⟨f, hf⟩ := map_surjective_of_isLocalization (loc S) (Image Q) A e.hom
  obtain ⟨g, hg⟩ := map_surjective_of_isLocalization (loc S) A (Image Q) e.inv
  exact ⟨⟨Q, f, g, by rw [hf, hg]; exact e.hom_inv_id,
    by rw [hf, hg]; exact e.inv_hom_id⟩⟩

namespace Resolution

variable {A B : MarkedSSetOver S} (a : Resolution A) (b : Resolution B)

theorem forward : IsCartesianEquivalence a.toSlice := by
  have h : IsIso ((loc S).map a.toSlice) :=
    ⟨⟨(loc S).map a.fromSlice, a.left, a.right⟩⟩
  have hw := (weakEquivalence_iff _).mp
    ((weakEquivalence_iff_localization_isIso a.toSlice).mpr h)
  rw [(models S).sliceWeak] at hw
  exact hw

theorem backward : IsCartesianEquivalence a.fromSlice := by
  have h : IsIso ((loc S).map a.fromSlice) :=
    ⟨⟨(loc S).map a.toSlice, a.right, a.left⟩⟩
  have hw := (weakEquivalence_iff _).mp
    ((weakEquivalence_iff_localization_isIso a.fromSlice).mpr h)
  rw [(models S).sliceWeak] at hw
  exact hw

def mapping :=
  (unstraightening S).map a.diagram.obj b.diagram.obj ≫
    MarkedSSet.sharpMapOverPostcomp _ b.toSlice ≫ sharpMapOverPrecomp a.fromSlice _

theorem weak {X : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p)
    (d : Resolution (MarkedSSetOver.mk (natural p hp) p)) :
    simplicialGeometricWeakEquivalences (a.mapping d) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _ (mapping_weak S a.diagram d.diagram)
    (simplicialGeometricWeakEquivalences.comp_mem _ _
      (postcomp _ (image_fibrant d.diagram) (isCartesianFibrant_natural p hp)
        d.toSlice d.forward)
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        ((isCartesianEquivalence_iff_sharpMapOverPrecomp _).mp a.backward p hp)))

end Resolution
end Enriched

namespace Comparison

variable {B X Y : SSet.{u+1}} {p : X ⟶ B} {q : Y ⟶ B}
    {F G : B ⟶ catInfinity.{u}} (c : Comparison p F) (d : Comparison q G)

/-- Resolve the original input fibration, prior to replacing it
by the classified Grothendieck construction. -/
def resolution : Enriched.Resolution (source p c.fib) :=
  (Enriched.exists_resolution _ (isCartesianFibrant_natural (opFunctor.map p) c.fib)).some

/-- From strict enriched diagrams to all marked maps of the two
Grothendieck constructions. The simplicial map on the left uses
the actual enriched unstraightening, including its higher action. -/
theorem resolved_mapping_weak :
    simplicialGeometricWeakEquivalences
      (c.resolution.mapping d.resolution ≫ c.mapping d) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _
    (c.resolution.weak (p := opFunctor.map q) d.fib d.resolution)
    (c.mapping_weak d)

end Comparison

end RSTT.Grothendieck.Straightening
