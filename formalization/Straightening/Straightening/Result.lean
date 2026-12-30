import Straightening.Geometric
import Straightening.Equivalence
import Straightening.Vertex
import Straightening.Large
import HigherToposTheory.Chapter5.SiftedPresheafGeneration

/-!
# The projection represented by the functor

The computation below concerns the functor on ordinary diagrams,
including the choice of inverse to the strictification map.
-/

open CategoryTheory HomotopicalAlgebra MonoidalClosed Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Straightening

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory
attribute [local instance] MarkedSSet.sharpSliceOrdinaryEnrichment
attribute [local instance] MarkedSimplicialPresheafDiagram.sharpDiagramOrdinaryEnrichment
attribute [local instance] Enriched.sliceModel Enriched.diagramModel

open Strictification

variable (S : SSet.{u}) (F : lift.obj S ⟶ catInfinity.{u})

def result : (Cocart S) _⦋0⦌ :=
  (unstraightenFunctor S).app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv _ _).symm F)

abbrev projection (v : (Cocart S) _⦋0⦌) :=
  ((coherentNerveVertexEquiv
    (bifibrantSimplicialCategory.{u,u+1,u,u+1} (MarkedSSetOver S.op))) v).down.obj.hom.hom

/-- The projective diagram used by the chosen inverse at F. -/
def rectified : BifibrantObject (Enriched.Diagrams S.op) :=
  (coherentNerveVertexEquiv (bifibrantSimplicialCategory.{u,u+1,u,u+1} (Enriched.Diagrams S.op))
    ((rectify S).map.app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv _ _).symm F))).down

theorem rectified_input :
    input S.op (rectified S F) =
      (rectify S).map.app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv _ _).symm F) :=
  Equiv.symm_apply_apply _ _

theorem rectified_homotopic :
    AreHomotopic (functorSimplicialSetVertexEquiv _ _
      ((covariant S).app (op ⦋0⦌) (input S.op (rectified S F)))) F := by
  rw [rectified_input, AreHomotopic, Equiv.symm_apply_apply]
  exact (rectify S).counit.nonempty_vertex_iso ((functorSimplicialSetVertexEquiv _ _).symm F)

/-- Evaluate the nerve of the right adjoint on a rectified vertex. -/
theorem result_marked :
    (coherentNerveVertexEquiv
      (bifibrantSimplicialCategory.{u,u+1,u,u+1} (MarkedSSetOver S.op))
      (result S F)).down.obj = (Enriched.unstraightening S.op).obj (rectified S F).obj :=
  bifibrantRightNerveMap_vertex (Enriched.adjunction S.op)
    (MarkedSSet.isCofibrant_markedSSetOver S.op (Enriched.models S.op).sliceCof)
    ((rectify S).map.app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv _ _).symm F))

theorem result_classifies :
    ClassifiesCartesianFibration (projection S (result S F)) (Diagram.code F) := by
  unfold projection
  rw [result_marked]
  exact (Strictification.geometric S (rectified S F)).of_areHomotopic (code_homotopic.mpr (rectified_homotopic S F))

end RSTT.Grothendieck.Straightening
