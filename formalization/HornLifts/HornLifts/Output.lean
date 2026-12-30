import HornLifts.Classified
import HornLifts.Pushforward
import HigherToposTheory.Chapter5.BicartesianClassificationDuality
import Straightening.Result

/-! # Comparing the actual output of the categorical equivalence -/

open CategoryTheory Limits SSet HigherToposTheory
open HigherToposTheory.PresentableFibrations
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts
open Straightening (result projection)
set_option backward.isDefEq.respectTransparency false

variable {S T X Y : SSet.{u}} {F : Straightening.lift.obj S ⟶ catInfinity.{u}}

/-- The comparison in the original small universe. -/
theorem small_between {p : X ⟶ S} {q : Y ⟶ S}
    (h : ClassifiesCocartesianFibration p F) (d : ClassifiesCocartesianFibration q F) :
    ∃ f : MapOver p q, SimplicialMap.IsCategoricalEquivalence f.hom := by
  let hp : IsCartesianFibration (opFunctor.map p) := h.1
  let hq : IsCartesianFibration (opFunctor.map q) := d.1
  have m := (MarkedSSet.exists_isCartesianEquivalence_iff hp
    (MarkedSSetOver.mk (MarkedSSet.natural (opFunctor.map q) hq) (opFunctor.map q))
    (MarkedSSet.rlp_markedAnodyne_naturalHom hq)).mpr
    (h.cartesianFibrationsEquivalent_op d)
  obtain ⟨g, hg⟩ := m
  refine ⟨opposite h.1 d.1 g, (MapOver.marked_iff h.1 d.1 _).mp ?_⟩
  rw [Equiv.symm_apply_apply]
  exact hg

/-- The small covariant projection at the vertex of the actual inverse functor. -/
def output (F : Straightening.lift.obj S ⟶ catInfinity.{u}) :=
  covariantProjection (projection S (result S F))

theorem output_classifies
    (F : Straightening.lift.obj S ⟶ catInfinity.{u}) :
    ClassifiesCocartesianFibration (output F) F :=
  covariant_classifies (Straightening.result_classifies S F)

theorem output_present
    (F : Straightening.lift.obj S ⟶ catInfinity.{u}) :
    Nonempty (Presents (Straightening.lift.map (output F)) F) :=
  present_covariant (Straightening.result_classifies S F)

theorem output_pullback
    (F : Straightening.lift.obj S ⟶ catInfinity.{u})
    (k : T ⟶ S) :
    ∃ f : MapOver (pullback.snd (output F) k) (output (Straightening.lift.map k ≫ F)),
      SimplicialMap.IsCategoricalEquivalence f.hom :=
  small_between ((output_classifies F).of_isPullback (IsPullback.of_hasPullback _ k))
    (output_classifies (Straightening.lift.map k ≫ F))

theorem output_transport
    (F : Straightening.lift.obj S ⟶ catInfinity.{u})
    (d : Δ[1] ⟶ S) {x y : catInfinity.{u} _⦋0⦌} (e : SSet.Edge x y)
    (w : classifierEdge F d = SSet.yonedaEquiv.symm e.edge)
    {g : pullback (output F) (edgeEndpointPoint d 0) ⟶ pullback (output F) (edgeEndpointPoint d 1)}
    (hg : (IntervalCorrespondence.ofEdge (output F) d).IsAssociatedLeft g) :
    AreEquivalentFunctors g (catInfinity.edgeToFunctor e) :=
  (output_classifies F).areEquivalentFunctors d hg (w.trans (edge_code e))

/-- The classifying map of the actual output is F, up to homotopy. -/
theorem output_recover (F : Straightening.lift.obj S ⟶ catInfinity.{u}) :
    AreHomotopic (Straightening.straighten (output F) (output_classifies F).1) F :=
  (Straightening.classifies (output F) _).areHomotopic (output_classifies F)

/-- The actual small output comes with the lifting geometry of a
dependent horn family, including the whole space of coherent choices. -/
def outputFamily (F : Straightening.lift.obj S ⟶ catInfinity.{u}) : Family S :=
  Family.ofCocartesian _ (output_classifies F).1

theorem output_reedy [S.Quasicategory] (F : Straightening.lift.obj S ⟶ catInfinity.{u}) :
    Relative (LeanFormalizations.CompleteSegalSpaces.coherentNerve.map (output F)) :=
  (category_family (output_classifies F).1).2.2

end RSTT.Grothendieck.HornLifts
