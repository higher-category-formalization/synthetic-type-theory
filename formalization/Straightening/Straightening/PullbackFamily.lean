module

public import Straightening.TransposedAction
public import Straightening.Strength
public import HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalSharpRestriction
import all Straightening.AmbientPullback
import all Straightening.TransposedAction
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

variable (a : K ⟶ diagramSharpMap F G)
    (b : K ⟶ diagramSharpMap ((res t).obj F) ((res t).obj G))

private theorem combine {A B C D E H J : SSet.{u}}
    {l : A ⟶ K ⊗ B} {r : C ⟶ K ⊗ D} {u : A ⟶ C} {v : B ⟶ D}
    (p : D ⟶ E) (c : E ⟶ H) (f : K ⊗ H ⟶ J)
    (e : u ≫ r = l ≫ (𝟙 K ⊗ₘ v)) :
    l ≫ (𝟙 K ⊗ₘ (v ≫ p ≫ c)) ≫ f =
    u ≫ r ≫ (𝟙 K ⊗ₘ p) ≫ (𝟙 K ⊗ₘ c) ≫ f := by
  rw [← Category.assoc u, e]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  rfl

private theorem transpose (hab : Respects t a b) :
    ((markedAdj (S := T)).homEquiv _ _).symm (action b) =
      unit t (sharpTensor K (unstraightenedLocal t F)) ≫
      (res t).map (tr t a) := by
  have hu := unstraighteningEnrichedMap_precomp (𝟙 (coherentRealization.obj T))
    ((res t).obj F) ((res t).obj G) b
  unfold Respects at hab
  refine hu.trans ?_
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  rw [← component_hom, ← component_hom, ccomp, ccomp, ccomp, crest,
    sharpDiagramTensorMap_component, hab, restrictedCounit]
  have h' := congrArg (fun w => (component w ((coherentRealization.map t).obj x)).hom)
    (precomp (originalUnstraighteningProjection t F) a)
  dsimp only at h'
  rw [ccomp, ccomp, ccomp, sharpDiagramTensorMap_component, sharpDiagramTensorMap_component] at h'
  let y := (coherentRealization.map t).obj x
  let u := (component (unit t (sharpTensor K (unstraightenedLocal t F))) x).hom
  have he := combine
    (component ((st S).map (originalUnstraighteningProjection t F)) y).hom
    (component ((markedAdj (S := S)).counit.app F) y).hom
    (component (diagramSharpMapHomEquiv F G K a) y).hom
    (tensor t (unstraightenedLocal t F) K x)
  exact he.trans (congrArg (u ≫ ·) h'.symm)

private theorem mate (hab : Respects t a b) :
    ((Over.mapPullbackAdj (sharp.map t)).homEquiv _ _
      (((sharpTensorBifunctor S).obj K).map (originalUnstraighteningProjection t F) ≫ action a)) ≫
      (unstraighteningRestriction t).hom.app G = action b := by
  let X := sharpTensor K (unstraightenedLocal t F)
  let f : (push t).obj X ⟶ unstraightenedGlobal G :=
    ((sharpTensorBifunctor S).obj K).map (originalUnstraighteningProjection t F) ≫ action a
  let E := (markedAdj (S := S)).homEquiv ((push t).obj X) G
  let D := (markedAdj (S := T)).homEquiv X ((res t).obj G)
  let R := res t
  have e := coherentMarkedUnstraighteningPullbackIso_homEquiv t (coherentRealization.map t)
    (𝟙 _) (𝟙 _) (h t) X G (E.symm f)
  have h₁ : E (E.symm f) = f := E.apply_symm_apply _
  have h₂ : D.symm (action b) = unit t X ≫ R.map (E.symm f) := transpose t a b hab
  rw [Adjunction.homEquiv_naturality_right] at e
  change (Over.mapPullbackAdj (sharp.map t)).homEquiv X _ (E (E.symm f)) ≫
      (unstraighteningRestriction t).hom.app G = D (unit t X ≫ R.map (E.symm f)) at e
  rw [h₁, ← h₂, Equiv.apply_symm_apply] at e
  exact e

/-- The projection of the comparison to the unstraightening on the original base. -/
def projection (F : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) :
    (Over.map (sharp.map t)).obj
        ((coherentMarkedUnstraighteningFunctor (𝟙 (coherentRealization.obj T))).obj
          ((res t).obj F)) ⟶
    (coherentMarkedUnstraighteningFunctor (𝟙 (coherentRealization.obj S))).obj F :=
  originalUnstraighteningProjection t F

/-- The projection intertwines the two actions of a family whenever the
restricted components are the same maps. -/
theorem project (hab : ∀ x : coherentRealization.obj T,
    HEq (component (diagramSharpMapHomEquiv ((res t).obj F) ((res t).obj G) K b) x).hom
      (component (diagramSharpMapHomEquiv F G K a) ((coherentRealization.map t).obj x)).hom) :
    (sharpTensorHomEquiv K _ _ (b ≫ Parameter.enriched (𝟙 (coherentRealization.obj T)) _ _)).left ≫
      (projection t G).left =
    sharp.obj K ◁ (projection t F).left ≫
      (sharpTensorHomEquiv K _ _ (a ≫ Parameter.enriched (𝟙 (coherentRealization.obj S)) _ _)).left := by
  have hab' : Respects t a b := fun x => eq_of_heq (hab x)
  have h₁ := congrArg (fun w => w.left ≫ (originalUnstraighteningProjection t G).left)
    (mate t a b hab')
  have h₂ := originalProjection_mate t G (sharpTensor K (unstraightenedLocal t F))
    (((sharpTensorBifunctor S).obj K).map (originalUnstraighteningProjection t F) ≫ action a)
  exact h₁.symm.trans (h₂.trans (congrArg (· ≫ (action a).left)
    (sharpTensor_map_obj_left K (originalUnstraighteningProjection t F))))

end RSTT.Grothendieck.Straightening.BaseChange
