import Straightening.CovariantNaturality

/-! # The marked base-change square before rectification -/

open CategoryTheory HomotopicalAlgebra Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Straightening

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

attribute [local instance] kanQuillenModelCategory Enriched.diagramModel Enriched.sliceModel
attribute [local instance] MarkedSimplicialPresheafDiagram.sharpDiagramOrdinaryEnrichment
attribute [local instance] MarkedSSet.sharpSliceOrdinaryEnrichment

open Enriched MarkedSSet

variable {S T : SSet.{u}} (t : T ⟶ S)

theorem pullback_square
    (i : ∀ F, (SharpPullback.allObjects t).obj ((unstraightening S).obj F) ≅
      (unstraightening T).obj ((diagramPullback t).obj F))
    (hn : ∀ F G, ((unstraightening S).map F G ≫ (SharpPullback.allObjects t).map
      ((unstraightening S).obj F) ((unstraightening S).obj G)) ≫
      eHomWhiskerLeft SSet.{u} ((SharpPullback.allObjects t).obj ((unstraightening S).obj F)) (i G).hom =
      ((diagramPullback t).map F G ≫ (unstraightening T).map
        ((diagramPullback t).obj F) ((diagramPullback t).obj G)) ≫
      eHomWhiskerRight SSet.{u} (i F).hom ((unstraightening T).obj ((diagramPullback t).obj G))) :
    AreHomotopic (nerveMap S ≫ simplicialNerveFunctor.map (liftBifibrant (onMarked t)))
      (simplicialNerveFunctor.map (liftBifibrant (restrictedUnstraightening t))) := by
  rw [nerveMap_eq, ← Functor.map_comp, ← liftBifibrant_comp]
  refine bifibrant_homotopy ((onBifibrant S).comp _ (onMarked t)) (restrictedUnstraightening t)
    (sharpSliceEnrichedModelTensors T (models T).sliceCof (models T).sliceWeak)
    (fun x => (i x.obj).hom) (fun x => inferInstanceAs (WeakEquivalence (i x.obj).hom))
    ?_
  intro x y
  exact hn x.obj y.obj

end RSTT.Grothendieck.Straightening
