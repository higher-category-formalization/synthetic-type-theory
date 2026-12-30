module

public import HigherToposTheory.Chapter3.MarkedUnstraighteningDetection
public import HigherToposTheory.Chapter3.MarkedStraighteningEquivalenceCriterion
import all HigherToposTheory.Chapter3.MarkedStraighteningEquivalenceCriterion
import all HigherToposTheory.Chapter3.MarkedDiagramSimplicialModel
import all HigherToposTheory.Chapter3.SharpSliceSimplicialModel
import all HigherToposTheory.Chapter1.EnrichedDiagramHomObjects

/-!
# Unstraightening a parameterized map

First pass the parameter inside unstraightening using the adjoint
of the tensor comparison. The remaining map is ordinary
unstraightening of the transpose of the family.
-/

public section

open CategoryTheory MonoidalCategory SSet HigherToposTheory
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck.Straightening.Parameter

open MarkedSSet MarkedSimplicialPresheafDiagram

set_option backward.isDefEq.respectTransparency false

attribute [-instance] MarkedSSet.sharpSliceEnrichment
attribute [local instance] sharpSliceOrdinaryEnrichment sharpDiagramOrdinaryEnrichment

variable {S K L : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ B) (F G : MarkedSimplicialPresheafDiagram B)

def strength (K : SSet.{u}) :
    sharpTensor K ((coherentMarkedUnstraighteningFunctor φ).obj F) ⟶
      (coherentMarkedUnstraighteningFunctor φ).obj (sharpDiagramTensor K F) :=
  (coherentMarkedStraighteningAdjunction φ).homEquiv _ _
    (markedSharpTensorComparison φ _ K ≫
      sharpDiagramTensorMap (𝟙 K) ((coherentMarkedStraighteningAdjunction φ).counit.app F))

/-- The Hom map of the enriched right adjoint with its concrete source and target. -/
def enriched :
    diagramSharpMap F G ⟶
      (sharpMapOver ((coherentMarkedUnstraighteningFunctor φ).obj F)
        ((coherentMarkedUnstraighteningFunctor φ).obj G) : SSet.{u}) :=
  (coherentMarkedUnstraighteningEnriched φ).map F G

theorem factor (a : K ⟶ diagramSharpMap F G) :
    sharpTensorHomEquiv K ((coherentMarkedUnstraighteningFunctor φ).obj F)
        ((coherentMarkedUnstraighteningFunctor φ).obj G)
        (a ≫ enriched φ F G) =
      strength φ F K ≫
        (coherentMarkedUnstraighteningFunctor φ).map (diagramSharpMapHomEquiv F G K a) := by
  rw [strength, ← Adjunction.homEquiv_naturality_right, ← Equiv.symm_apply_eq, Category.assoc]
  exact unstraighteningEnrichedMap_precomp φ F G a

theorem strength_natural (k : K ⟶ L) :
    ((sharpTensorBifunctor S).map k).app ((coherentMarkedUnstraighteningFunctor φ).obj F) ≫
        strength φ F L =
      strength φ F K ≫ (coherentMarkedUnstraighteningFunctor φ).map
        (sharpDiagramTensorMap k (𝟙 F)) := by
  rw [strength, strength, ← Adjunction.homEquiv_naturality_left,
    ← Adjunction.homEquiv_naturality_right, ← Category.assoc,
    markedSharpTensorComparison_natural_param, Category.assoc, Category.assoc]
  exact congrArg
    (fun t ↦ (coherentMarkedStraighteningAdjunction φ).homEquiv _ _
      (markedSharpTensorComparison φ _ K ≫ t))
    (((sharpDiagramTensorBifunctor B).map
      ((coherentMarkedStraighteningAdjunction φ).counit.app F)).naturality k)

end RSTT.Grothendieck.Straightening.Parameter
