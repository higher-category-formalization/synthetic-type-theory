import Straightening.DiagramPullback
import Straightening.ProjectiveReplacement
import Straightening.EnrichedHomotopy
import Straightening.MarkedPullback

/-! # Restriction through the enriched right adjoint

Applying unstraightening to a projective replacement gives a comparison
with direct unstraightening of the restricted diagram. The comparison
acts on the entire coherent nerve.
-/

open CategoryTheory HomotopicalAlgebra Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Straightening

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory uliftEnrichment
attribute [local instance] Enriched.diagramModel Enriched.sliceModel
attribute [local instance] MarkedSimplicialPresheafDiagram.sharpDiagramOrdinaryEnrichment
attribute [local instance] MarkedSSet.sharpSliceOrdinaryEnrichment

open Enriched Strictification MarkedSSet

section Lifts

variable {A B C : Type (u+1)} [Category.{u} A] [Category.{u} B] [Category.{u} C]
    [ModelCategory A] [ModelCategory B] [ModelCategory C]
    [EnrichedCategory SSet.{u} A] [EnrichedOrdinaryCategory SSet.{u} B]
    [EnrichedCategory SSet.{u} C]
    (F G : EnrichedFunctor SSet.{u} (BifibrantObject A) (BifibrantObject B))

theorem liftBifibrant_comp
    (H : EnrichedFunctor SSet.{u} (BifibrantObject B) (BifibrantObject C)) :
    liftBifibrant (F.comp _ H) = liftBifibrant F ≫ liftBifibrant H := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun x y => ?_)
  change _ ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rfl

private def downObjects : EnrichedFunctor SSet.{u} (ULift.{u+1} (BifibrantObject A))
    (BifibrantObject B) where
  obj x := F.obj x.down
  map x y := F.map x.down y.down
  map_id x := F.map_id x.down
  map_comp x y z := F.map_comp x.down y.down z.down

theorem bifibrant_homotopy (M : EnrichedModelTensors SSet.{u} B)
    (q : ∀ x, (F.obj x).obj ⟶ (G.obj x).obj)
    (hq : ∀ x, WeakEquivalence (q x))
    (hn : ∀ x y, F.map x y ≫ eHomWhiskerLeft SSet.{u} (F.obj x).obj (q y) =
      G.map x y ≫ eHomWhiskerRight SSet.{u} (q x) (G.obj y).obj) :
    AreHomotopic (simplicialNerveFunctor.map (liftBifibrant F))
      (simplicialNerveFunctor.map (liftBifibrant G)) :=
  lifted_homotopy M (downObjects F) (downObjects G) (fun x => q x.down)
    (fun x => hq x.down) (fun x y => hn x.down y.down)

end Lifts

variable {S T : SSet.{u}} (t : T ⟶ S)

def underivedRestriction : EnrichedFunctor SSet.{u}
    (BifibrantObject (Diagrams S)) (Diagrams T) where
  obj x := (diagramPullback t).obj x.obj
  map x y := (diagramPullback t).map x.obj y.obj
  map_id x := (diagramPullback t).map_id x.obj
  map_comp x y z := (diagramPullback t).map_comp x.obj y.obj z.obj

theorem replacement :
    ∃ (Q : EnrichedFunctor SSet.{u} (BifibrantObject (Diagrams S)) (BifibrantObject (Diagrams T)))
      (q : ∀ x, (Q.obj x).obj ⟶ (diagramPullback t).obj x.obj),
      (∀ x, trivialFibrations (Diagrams T) (q x)) ∧
      ∀ x y, Q.map x y ≫ eHomWhiskerLeft SSet.{u} (Q.obj x).obj (q y) =
        (diagramPullback t).map x.obj y.obj ≫
          eHomWhiskerRight SSet.{u} (q x) ((diagramPullback t).obj y.obj) :=
  enriched_replacement T (underivedRestriction t) (fun x => diagramPullback_fibrant t x.obj)

section General
variable {A B C : Type (u+1)} [Category.{u} A] [Category.{u} B] [Category.{u} C]
    [ModelCategory A] [ModelCategory B] [ModelCategory C]
    [EnrichedCategory SSet.{u} A] [EnrichedOrdinaryCategory SSet.{u} B]
    [EnrichedOrdinaryCategory SSet.{u} C]
    (U : EnrichedFunctor SSet.{u} B C) {L : C ⥤ B} {adj : L ⊣ enrichedUnderlying U}
    (a : IsQuillenAdjunction adj) (hc : ∀ x : C, IsCofibrant x)
    (R : EnrichedFunctor SSet.{u} (BifibrantObject A) B) (hr : ∀ x, IsFibrant (R.obj x))

theorem rightNerve_eq :
    bifibrantRightNerveMap (G := U) a hc =
      simplicialNerveFunctor.map (liftBifibrant (bifibrantRightAdjoint (G := U) a hc)) := rfl

def rightApplied : EnrichedFunctor SSet.{u} (BifibrantObject A) (BifibrantObject C) where
  obj x := ⟨U.obj (R.obj x), hc _, by
    have := hr x
    exact a.isFibrant_obj (R.obj x)⟩
  map x y := R.map x y ≫ U.map (R.obj x) (R.obj y)
  map_id x := (R.comp _ U).map_id x
  map_comp x y z := (R.comp _ U).map_comp x y z

theorem right_comparison (M : EnrichedModelTensors SSet.{u} C)
    (Q : EnrichedFunctor SSet.{u} (BifibrantObject A) (BifibrantObject B))
    (q : ∀ x, (Q.obj x).obj ⟶ R.obj x)
    (hq : ∀ x, trivialFibrations B (q x))
    (hn : ∀ x y, Q.map x y ≫ eHomWhiskerLeft SSet.{u} (Q.obj x).obj (q y) =
      R.map x y ≫ eHomWhiskerRight SSet.{u} (q x) (R.obj y)) :
    AreHomotopic
      (simplicialNerveFunctor.map (liftBifibrant Q) ≫ bifibrantRightNerveMap (G := U) a hc)
      (simplicialNerveFunctor.map (liftBifibrant (rightApplied U a hc R hr))) := by
  rw [rightNerve_eq, ← Functor.map_comp, ← liftBifibrant_comp]
  apply bifibrant_homotopy _ _ M (fun x => (enrichedUnderlying U).map (q x))
  · intro x
    have := hr x
    have := ((mem_trivialFibrations_iff _).1 (hq x)).2
    exact a.map_fibrant_weakEquivalence _
  · intro x y
    exact enriched_map_natural U (Q.map x y) (R.map x y) (q x) (q y) (hn x y)

end General


def onBifibrant (S : SSet.{u}) : EnrichedFunctor SSet.{u}
    (BifibrantObject (Diagrams S)) (BifibrantObject (MarkedSSetOver S)) :=
  bifibrantRightAdjoint (G := coherentMarkedUnstraighteningEnriched (𝟙 (Label S))) (adjunction S)
    (isCofibrant_markedSSetOver S (models S).sliceCof)

theorem nerveMap_eq (S : SSet.{u}) :
    nerveMap S = simplicialNerveFunctor.map (liftBifibrant (onBifibrant S)) :=
  rightNerve_eq (coherentMarkedUnstraighteningEnriched (𝟙 (Label S))) (adjunction S)
    (isCofibrant_markedSSetOver S (models S).sliceCof)

def restrictedUnstraightening : EnrichedFunctor SSet.{u}
    (BifibrantObject (Diagrams S)) (BifibrantObject (MarkedSSetOver T)) :=
  rightApplied (coherentMarkedUnstraighteningEnriched (𝟙 (Label T))) (adjunction T)
    (isCofibrant_markedSSetOver T (models T).sliceCof)
    (underivedRestriction t) (fun x => diagramPullback_fibrant t x.obj)

theorem restricted_comparison
    (Q : EnrichedFunctor SSet.{u} (BifibrantObject (Diagrams S)) (BifibrantObject (Diagrams T)))
    (q : ∀ x, (Q.obj x).obj ⟶ (diagramPullback t).obj x.obj)
    (hq : ∀ x, trivialFibrations (Diagrams T) (q x))
    (hn : ∀ x y, Q.map x y ≫ eHomWhiskerLeft SSet.{u} (Q.obj x).obj (q y) =
      (diagramPullback t).map x.obj y.obj ≫
        eHomWhiskerRight SSet.{u} (q x) ((diagramPullback t).obj y.obj)) :
    AreHomotopic (mapPresentation Q ≫ nerveMap T)
      (simplicialNerveFunctor.map (liftBifibrant (restrictedUnstraightening t))) :=
  right_comparison (coherentMarkedUnstraighteningEnriched (𝟙 (Label T))) (adjunction T)
    (isCofibrant_markedSSetOver T (models T).sliceCof)
    (underivedRestriction t) (fun x => diagramPullback_fibrant t x.obj)
    (sharpSliceEnrichedModelTensors T (models T).sliceCof (models T).sliceWeak) Q q hq hn

end RSTT.Grothendieck.Straightening
