import HigherToposTheory.Chapter2.SimplicialPresheafChangeOfBaseEquivalence
import HigherToposTheory.Chapter3.MarkedStraighteningIdentityLabelEquivalence
import HigherToposTheory.Chapter3.MarkedStraighteningEquivalenceCriterion

/-!
# Higher maps for the original marked straightening adjunction

We work over an arbitrary simplicial set, with the identity label on
its coherent realization. The projective presentation here consists
of enriched marked presheaves. Its objects are not raw maps to Cat∞.
-/

open CategoryTheory HomotopicalAlgebra SSet HigherToposTheory
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck.Straightening.Enriched

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory
attribute [local instance] MarkedSSet.sharpSliceOrdinaryEnrichment
attribute [local instance] MarkedSimplicialPresheafDiagram.sharpDiagramOrdinaryEnrichment

abbrev Label (S : SSet.{u}) := coherentRealization.obj S
abbrev Diagrams (S : SSet.{u}) := MarkedSimplicialPresheafDiagram (Label S)

/-- Record the two model structures chosen together by the identity-label theorem.
The criterion refers to the enriched adjunction, whose right adjoint acts on
the sharp mapping spaces. -/
structure Models (S : SSet.{u}) where
  overModel : ModelCategory (MarkedSSetOver S)
  projective : ModelCategory (Diagrams S)
  sliceCof : letI := overModel
    cofibrations (MarkedSSetOver S) = MarkedSSet.cofibrationsOver S
  sliceWeak : letI := overModel
    weakEquivalences (MarkedSSetOver S) = MarkedSSet.cartesianEquivalences S
  diagCof : letI := projective
    cofibrations (Diagrams S) = MarkedSimplicialPresheafDiagram.projectiveCofibrations (Label S)
  diagWeak : letI := projective
    weakEquivalences (Diagrams S) =
      MarkedSimplicialPresheafDiagram.objectwiseCartesianEquivalences (Label S)
  diagFib : letI := projective
    fibrations (Diagrams S) = MarkedSimplicialPresheafDiagram.projectiveFibrations (Label S)
  criterion : letI := overModel
    letI := projective
    (isQuillenAdjunction_enriched (𝟙 (Label S)) sliceCof sliceWeak diagCof diagWeak).WeakEquivalenceCriterion

/-- Instantiate HTT 3.2.0.1 and transfer the criterion along the underlying
natural isomorphism of the enriched right adjoint. -/
theorem models_exist (S : SSet.{u}) : Nonempty (Models S) := by
  obtain ⟨M, N, q, hC, hW, _, hD, hV, hF, _, hQ⟩ :=
    exists_originalMarkedStraighteningIdentityLabelEquivalence.{u}
  let := M S
  let := N (Label S)
  refine ⟨⟨M S, N (Label S), hC S, hW S, hD _, hV _, hF _, ?_⟩⟩
  let q' := isQuillenAdjunction_enriched (𝟙 (Label S)) (hC S) (hW S) (hD _) (hV _)
  exact (IsQuillenAdjunction.weakEquivalenceCriterion_of_natIsoRight
    (q S) q' (coherentMarkedUnstraighteningEnriched_underlyingIso (𝟙 (Label S))).symm).mp (hQ S)

def models (S : SSet.{u}) : Models S := (models_exist S).some

variable (S : SSet.{u})

@[instance_reducible] def sliceModel : ModelCategory (MarkedSSetOver S) := (models S).overModel
@[instance_reducible] def diagramModel : ModelCategory (Diagrams S) := (models S).projective

attribute [local instance] sliceModel diagramModel

/-- The right adjoint on the original slice mapping spaces. -/
def unstraightening : EnrichedFunctor SSet.{u} (Diagrams S) (MarkedSSetOver S) :=
  coherentMarkedUnstraighteningEnriched (𝟙 (Label S))

theorem adjunction : IsQuillenAdjunction (coherentMarkedStraighteningEnrichedAdjunction (𝟙 (Label S))) :=
  isQuillenAdjunction_enriched (𝟙 (Label S)) (models S).sliceCof (models S).sliceWeak
    (models S).diagCof (models S).diagWeak

/-- HTT 3.2.4.1 on the enriched Hom objects. -/
theorem enriched_equivalence :
    IsBifibrantEnrichedWeakEquivalence (V := SSet.{u}) (G := unstraightening S) :=
  (markedStraightening_quillenEquivalence_iff_bifibrantEnrichedWeakEquivalence
    (𝟙 (Label S)) (models S).sliceCof (models S).sliceWeak
    (models S).diagCof (models S).diagWeak (models S).diagFib).mp (models S).criterion

theorem mapping_weak (X Y : BifibrantObject (Diagrams S)) :
    simplicialGeometricWeakEquivalences ((unstraightening S).map X.obj Y.obj) :=
  (weakEquivalence_iff _).mp ((enriched_equivalence S).1 X Y)

/-- The coherent nerve of the restricted right adjoint. -/
def nerveMap :=
  bifibrantRightNerveMap (adjunction S)
    (MarkedSSet.isCofibrant_markedSSetOver S (models S).sliceCof)

theorem nerve_equivalence : SimplicialMap.IsCategoricalEquivalence (nerveMap S) :=
  (markedStraightening_quillenEquivalence_iff_bifibrantNerveEquivalence
    (𝟙 (Label S)) (models S).sliceCof (models S).sliceWeak
    (models S).diagCof (models S).diagWeak (models S).diagFib).mp (models S).criterion

end RSTT.Grothendieck.Straightening.Enriched
