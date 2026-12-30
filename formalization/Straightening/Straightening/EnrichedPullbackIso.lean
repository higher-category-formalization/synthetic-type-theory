import Straightening.WhiskerSquare
import Straightening.PullbackNaturality

/-!
# The base change isomorphism on unstraightening

The components of the original pullback mate satisfy naturality for the entire
sharp mapping simplicial sets. This gives an isomorphism in the enriched
functor category, before restricting to bifibrant diagrams.
-/

open CategoryTheory MonoidalCategory HigherToposTheory HigherToposTheory.MarkedSSet
open HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section
universe u

namespace RSTT.Grothendieck.Straightening

open Enriched
set_option backward.isDefEq.respectTransparency false
attribute [local instance] sharpSliceOrdinaryEnrichment sharpDiagramOrdinaryEnrichment

variable {S T : SSet.{u}} (t : T ⟶ S)

/-- Enriched naturality in the direction detected by the pullback projections. -/
theorem pullbackIso_inv_natural (F G : Diagrams S) :
    ((diagramPullback t).map F G ≫ (unstraightening T).map _ _) ≫
      eHomWhiskerLeft SSet.{u} _ (pullbackIso t G).inv =
    ((unstraightening S).map F G ≫ (SharpPullback.allObjects t).map _ _) ≫
      eHomWhiskerRight SSet.{u} (pullbackIso t F).inv _ := by
  have h := pullbackIso_inv_family t F G (𝟙 (diagramSharpMap F G))
  rw [Category.id_comp, Category.id_comp] at h
  exact NaturalSquares.whisker_square (pullbackIso t F).inv (pullbackIso t G).inv _ _ h

/-- The unstraightening comparison is natural in all simplicial degrees. -/
theorem pullbackIso_hom_natural (F G : Diagrams S) :
    ((unstraightening S).map F G ≫ (SharpPullback.allObjects t).map _ _) ≫
      eHomWhiskerLeft SSet.{u} _ (pullbackIso t G).hom =
    ((diagramPullback t).map F G ≫ (unstraightening T).map _ _) ≫
      eHomWhiskerRight SSet.{u} (pullbackIso t F).hom _ :=
  NaturalSquares.invert (pullbackIso t F) (pullbackIso t G) _ _
    (pullbackIso_inv_natural t F G)

/-- The comparison as an isomorphism of simplicially enriched functors. -/
def enrichedPullbackIso :
    EnrichedFunctorCategory.of ((unstraightening S).comp _ (SharpPullback.allObjects t)) ≅
      EnrichedFunctorCategory.of ((diagramPullback t).comp _ (unstraightening T)) :=
  NaturalSquares.enrichedIso ((unstraightening S).comp _ (SharpPullback.allObjects t))
    ((diagramPullback t).comp _ (unstraightening T)) (pullbackIso t) (pullbackIso_hom_natural t)

/-- The same comparison between the ordinary underlying functors. -/
def underlyingPullbackIso :
    enrichedUnderlying ((unstraightening S).comp _ (SharpPullback.allObjects t)) ≅
      enrichedUnderlying ((diagramPullback t).comp _ (unstraightening T)) :=
  NaturalSquares.underlyingIso ((unstraightening S).comp _ (SharpPullback.allObjects t))
    ((diagramPullback t).comp _ (unstraightening T)) (pullbackIso t) (pullbackIso_hom_natural t)

theorem enrichedPullbackIso_app (F : Diagrams S) :
    EnrichedFunctorCategory.app (enrichedPullbackIso t).hom F =
      (ForgetEnrichment.equivInverse SSet.{u} (MarkedSSetOver T)).map (pullbackIso t F).hom :=
  rfl

theorem underlyingPullbackIso_app (F : Diagrams S) :
    (underlyingPullbackIso t).app F = pullbackIso t F := rfl

end RSTT.Grothendieck.Straightening
