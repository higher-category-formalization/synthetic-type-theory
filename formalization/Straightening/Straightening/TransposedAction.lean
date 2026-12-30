module

public import Straightening.AmbientPullback
public import Straightening.Strength
public import HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalSharpRestriction
import all Straightening.AmbientPullback
import all Straightening.Strength
import all HigherToposTheory.Chapter3.MarkedStraighteningEquivalenceCriterion
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalSharpRestriction
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalScalarFamilyBaseChange
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeProjections
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnit
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalPullbackMate
import all HigherToposTheory.Chapter3.MarkedDiagramSimplicialModel
import all HigherToposTheory.Chapter3.SharpSliceSimplicialModel

/-!
# Pullback of a family in the sharp enrichment

Compare the transposes componentwise. The comparison unit on the product
accounts for the parameter and the counit accounts for the diagram variable.
-/

public section

open CategoryTheory MonoidalCategory SSet HigherToposTheory
open scoped Simplicial
open HigherToposTheory.MarkedSSet HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

universe u

namespace RSTT.Grothendieck.Straightening.BaseChange

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option maxRecDepth 5000

variable {T S K : SSet.{u}} (t : T ⟶ S)
    {F G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)}

abbrev res := MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map t)

private abbrev action (a : K ⟶ diagramSharpMap F G) :=
  sharpTensorHomEquiv K (unstraightenedGlobal F) (unstraightenedGlobal G)
    (a ≫ unstraighteningEnrichedMap (𝟙 (coherentRealization.obj S)) F G)

private theorem precomp {X : MarkedSSetOver S} (p : X ⟶ unstraightenedGlobal F)
    (a : K ⟶ diagramSharpMap F G) :
    ((markedAdj (S := S)).homEquiv _ G).symm
        (((sharpTensorBifunctor S).obj K).map p ≫ action a) =
    markedSharpTensorComparison (𝟙 _) X K ≫
      sharpDiagramTensorMap (𝟙 K) ((st S).map p) ≫
      sharpDiagramTensorMap (𝟙 K) ((markedAdj (S := S)).counit.app F) ≫
      diagramSharpMapHomEquiv F G K a := by
  let q := ((sharpTensorBifunctor S).obj K).map p
  let e := (𝟙 (coherentRealization.obj S))
  let c := markedSharpTensorComparison e (unstraightenedGlobal F) K
  let d := sharpDiagramTensorMap (𝟙 K) ((markedAdj (S := S)).counit.app F) ≫
    diagramSharpMapHomEquiv F G K a
  exact ((markedAdj (S := S)).homEquiv_naturality_left_symm q (action a)).trans
    ((congrArg ((st S).map q ≫ ·) (unstraighteningEnrichedMap_precomp e F G a)).trans
      ((Category.assoc ((st S).map q) c d).symm.trans
        ((congrArg (· ≫ d) (markedSharpTensorComparison_natural_obj e p K)).trans
          (Category.assoc _ _ _))))

private theorem restrictedCounit (F : MarkedSimplicialPresheafDiagram (coherentRealization.obj S))
    (x : coherentRealization.obj T) :
    (component ((markedAdj (S := T)).counit.app ((res t).obj F)) x).hom =
    (component (unit t (unstraightenedLocal t F)) x).hom ≫
      (component ((st S).map (originalUnstraighteningProjection t F))
        ((coherentRealization.map t).obj x)).hom ≫
      (component ((markedAdj (S := S)).counit.app F) ((coherentRealization.map t).obj x)).hom := by
  have e := congrArg (fun m => (component m x).hom) (originalUnstraighteningCounit_restriction t F)
  dsimp only at e
  rw [ccomp, crest, ccomp] at e
  exact e

private def Respects (a : K ⟶ diagramSharpMap F G)
    (b : K ⟶ diagramSharpMap ((res t).obj F) ((res t).obj G)) : Prop :=
  ∀ x : coherentRealization.obj T,
    (component (diagramSharpMapHomEquiv ((res t).obj F) ((res t).obj G) K b) x).hom =
      (component (diagramSharpMapHomEquiv F G K a) ((coherentRealization.map t).obj x)).hom

variable (a : K ⟶ diagramSharpMap F G)
    (b : K ⟶ diagramSharpMap ((res t).obj F) ((res t).obj G))

private abbrev source :
    (push t).obj (sharpTensor K (unstraightenedLocal t F)) ⟶ unstraightenedGlobal G :=
  ((sharpTensorBifunctor S).obj K).map (originalUnstraighteningProjection t F) ≫ action a

private abbrev tr :
    (st S).obj ((push t).obj (sharpTensor K (unstraightenedLocal t F))) ⟶ G :=
  ((markedAdj (S := S)).homEquiv _ G).symm (source t a)

end RSTT.Grothendieck.Straightening.BaseChange
