import Straightening.MarkedRestriction
import Straightening.EnrichedPullbackIso
import Straightening.BaseAction
import HigherToposTheory.Chapter4.GeometricUniverseLift

/-! # Base change of straightening on the full coherent nerve -/

open CategoryTheory HomotopicalAlgebra MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Straightening

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Enriched.diagramModel Enriched.sliceModel
attribute [local instance] funCat_quasicategory cocart_quasicategory
attribute [local instance] MarkedSimplicialPresheafDiagram.sharpDiagramOrdinaryEnrichment

open Enriched

variable {S T R : SSet.{u}} (t : T ⟶ S)

/-- The right-hand square on the projective presentation, induced by
the natural isomorphism of enriched functors. -/
theorem realized_pullback :
    AreHomotopic (realize S ≫ markedPullback t)
      (simplicialNerveFunctor.map (liftBifibrant (restrictedUnstraightening (opFunctor.map t)))) :=
  pullback_square (opFunctor.map t) (pullbackIso _) (pullbackIso_hom_natural _)

/-- Unstraightening commutes with the nerve of actual marked pullback. -/
theorem marked_unstraighten :
    AreHomotopic (unstraightenFunctor S ≫ markedPullback t)
      (restrict t ≫ unstraightenFunctor T) := by
  rw [unstraightenFunctor, Category.assoc]
  exact ((realized_pullback t).comp_left (rectify S).map).trans (realize_restriction t)

/-- Literal and transported base change are naturally equivalent. -/
theorem marked_reindex : AreHomotopic (markedPullback t) (reindex t) := by
  have h := (straightening_equivalence S).2.comp_right (markedPullback t)
  rw [Category.assoc, Category.id_comp] at h
  exact h.symm.trans ((marked_unstraighten t).comp_left (straightenFunctor S))

theorem marked_straighten :
    AreHomotopic (markedPullback t ≫ straightenFunctor T)
      (straightenFunctor S ≫ restrict t) :=
  ((marked_reindex t).comp_right (straightenFunctor T)).trans (reindex_straighten t)

theorem markedPullback_id (S : SSet.{u}) :
    AreHomotopic (markedPullback (𝟙 S)) (𝟙 (Cocart S)) :=
  (marked_reindex (𝟙 S)).trans (reindex_id S)

theorem markedPullback_comp (r : R ⟶ T) :
    AreHomotopic (markedPullback t ≫ markedPullback r) (markedPullback (r ≫ t)) :=
  ((marked_reindex t).comp_right (markedPullback r)).trans
    (((marked_reindex r).comp_left (reindex t)).trans
      ((reindex_comp t r).trans (marked_reindex (r ≫ t)).symm))

/-- Pullback along any categorical equivalence of simplicial sets
is an equivalence of the cocartesian quasicategories. -/
theorem markedPullback_equivalence (ht : SimplicialMap.IsCategoricalEquivalence t) :
    SimplicialMap.IsCategoricalEquivalence (markedPullback t) := by
  have ht' : SimplicialMap.IsCategoricalEquivalence (lift.map t) :=
    .of_categoricalEquivalences _ (categoricalEquivalences_uliftFunctor_map ht.categoricalEquivalences)
  have hr : SimplicialMap.IsCategoricalEquivalence (reindex t) :=
    (straighten_equivalence S).comp
      ((ht'.functorSimplicialSet_precomp catInfinity).comp (unstraighten_equivalence T))
  let g := Inverse.choose hr
  have h := marked_reindex t
  exact .of_categoricalEquivalences _ ((categoricalEquivalences_iff_exists_inverse _).2
    ⟨g.map, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp ((h.comp_right g.map).trans g.unit),
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp ((h.comp_left g.map).trans g.counit)⟩)

theorem markedPullback_homotopic [S.Quasicategory] {r : T ⟶ S} (h : AreHomotopic t r) :
    AreHomotopic (markedPullback t) (markedPullback r) :=
  (marked_reindex t).trans
    ((reindex_homotopic S T h).trans (marked_reindex r).symm)

/-- The internal action specializes to marked pullback up to natural equivalence. -/
theorem baseAction_marked :
    AreHomotopic ((λ_ (Cocart S)).inv ≫ curry' (lift.map t) ▷ Cocart S ≫ baseAction S T)
      (markedPullback t) := by
  rw [baseAction_at]
  exact (marked_reindex t).symm

theorem parameter_equivalence (S : SSet.{u}) (K : SSet.{u+1}) :
    SimplicialMap.IsCategoricalEquivalence ((ihom K).map (unstraightenFunctor S)) :=
  (unstraighten_equivalence S).functorSimplicialSet_postcomp K

/-- The naturality square on the functor quasicategories of K-shaped diagrams. -/
theorem parameter_naturality (K : SSet.{u+1}) :
    AreHomotopic ((ihom K).map (unstraightenFunctor S) ≫ (ihom K).map (markedPullback t))
      ((ihom K).map (restrict t) ≫ (ihom K).map (unstraightenFunctor T)) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply Strictification.Parametric.via_uncurry
  rw [uncurry_ihom_map, uncurry_ihom_map]
  exact (marked_unstraighten t).comp_left _

end RSTT.Grothendieck.Straightening
