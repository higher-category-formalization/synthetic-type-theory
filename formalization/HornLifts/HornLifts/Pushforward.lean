import HornLifts.Universal
import Straightening.Geometry
import HigherToposTheory.Chapter3.CatInfinityMappingSpaces
import HigherToposTheory.Chapter5.CompactlyGeneratedDuality

/-! # Reading transport in the covariant universal family -/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories HigherToposTheory.PresentableFibrations
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts

variable {B X T Y : SSet.{u+1}} {p : X ⟶ B} {q : Y ⟶ T}
  {x y : catInfinity.{u} _⦋0⦌} {F : B ⟶ catInfinity.{u}}

theorem edge_code (e : SSet.Edge x y) :
    SSet.yonedaEquiv.symm e.edge = catInfinityEdgeOf
      (C := catInfinity.vertexEquiv x) (D := catInfinity.vertexEquiv y)
      (catInfinity.edgeToFunctor e) := by
  exact congrArg Subtype.val ((catInfinity.edgeEquiv (catInfinity.vertexEquiv x)
    (catInfinity.vertexEquiv y)).symm_apply_apply e.toCoherentNerveEdge).symm

theorem classification (c : Straightening.Comparison p F) :
    ClassifiesLargeCocartesianFibration p F :=
  ⟨c.fib, Straightening.large_iff.mp ⟨c⟩⟩

theorem transport (c : Straightening.Comparison p F)
    (d : Δ[1] ⟶ B) (e : SSet.Edge x y) (w : d ≫ F = SSet.yonedaEquiv.symm e.edge)
    {g : pullback p (edgeEndpointPoint d 0) ⟶ pullback p (edgeEndpointPoint d 1)}
    (hg : (IntervalCorrespondence.ofEdge p d).IsAssociatedLeft g) :
    AreEquivalentFunctors g (Straightening.lift.map (catInfinity.edgeToFunctor e)) :=
  (classification c).areEquivalentFunctors_edgePushforward d hg (w.trans (edge_code e))

theorem universal_transport (e : SSet.Edge x y)
    {g : pullback universal.{u}.projection (edgeEndpointPoint (SSet.yonedaEquiv.symm e.edge) 0) ⟶
      pullback universal.{u}.projection (edgeEndpointPoint (SSet.yonedaEquiv.symm e.edge) 1)}
    (hg : (IntervalCorrespondence.ofEdge universal.{u}.projection
      (SSet.yonedaEquiv.symm e.edge)).IsAssociatedLeft g) :
    AreEquivalentFunctors g (Straightening.lift.map (catInfinity.edgeToFunctor e)) :=
  transport (Straightening.roundTrip (𝟙 _)).some _ e (Category.comp_id _) hg

theorem family_transport (F : B ⟶ catInfinity.{u}) (d : Δ[1] ⟶ B)
    (e : SSet.Edge x y) (w : d ≫ F = SSet.yonedaEquiv.symm e.edge)
    {g : pullback (familyOf F).projection (edgeEndpointPoint d 0) ⟶
      pullback (familyOf F).projection (edgeEndpointPoint d 1)}
    (hg : (IntervalCorrespondence.ofEdge (familyOf F).projection d).IsAssociatedLeft g) :
    AreEquivalentFunctors g (Straightening.lift.map (catInfinity.edgeToFunctor e)) :=
  transport (Straightening.roundTrip F).some d e w hg

theorem pullback_transport (F : B ⟶ catInfinity.{u})
    {a : Y ⟶ (familyOf F).total} {k : T ⟶ B}
    (h : IsPullback a q (familyOf F).projection k) (d : Δ[1] ⟶ T)
    (e : SSet.Edge x y) (w : d ≫ k ≫ F = SSet.yonedaEquiv.symm e.edge)
    {g : pullback q (edgeEndpointPoint d 0) ⟶ pullback q (edgeEndpointPoint d 1)}
    (hg : (IntervalCorrespondence.ofEdge q d).IsAssociatedLeft g) :
    AreEquivalentFunctors g (Straightening.lift.map (catInfinity.edgeToFunctor e)) :=
  transport ((Straightening.roundTrip F).some.baseChange h).some d e w hg

theorem family_fiber (F : B ⟶ catInfinity.{u}) (s : Δ[0] ⟶ B) :
    ∃ f : pullback (familyOf F).projection s ⟶
      Straightening.lift.obj (catInfinity.vertexEquiv (SSet.yonedaEquiv (s ≫ F))).1,
      SSet.categoricalEquivalences f :=
  (classification (Straightening.roundTrip F).some).exists_lifted_fiber_equivalence s

end RSTT.Grothendieck.HornLifts
