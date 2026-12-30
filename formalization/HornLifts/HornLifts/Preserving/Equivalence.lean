import HornLifts.Preserving.Comparison
import Straightening.Naturality

/-! Comparison with ordinary functors to Cat∞ and base change. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts.Diagrams
open Higher MarkedSSet
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1400
set_option maxHeartbeats 145000

variable {B X Y Z K : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {r : Z ⟶ B}

open Straightening
attribute [local instance] funCat_quasicategory cocart_quasicategory

attribute [local instance] preserving_quasicategory

variable (B : SSet.{u})

/-- External comparison, applied after constructing the non-full subcategory. -/
def unstraighten : FunCat B ⟶ preserving B.op :=
  unstraightenFunctor B ≫ (comparison B).hom

def straighten : preserving B.op ⟶ FunCat B :=
  (comparison B).inv ≫ straightenFunctor B

theorem unstraighten_factor :
    unstraighten B ≫ forgetToSlice B.op = unstraightenFunctor B ≫ toSlice B :=
  Category.assoc ..

theorem unstraighten_equiv : SimplicialMap.IsCategoricalEquivalence (unstraighten B) :=
  (unstraighten_equivalence B).comp (.of_isIso _)

theorem straighten_equiv : SimplicialMap.IsCategoricalEquivalence (straighten B) :=
  (SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp (straighten_equivalence B)

theorem inverse :
    AreHomotopic (unstraighten B ≫ straighten B) (𝟙 (FunCat B)) ∧
    AreHomotopic (straighten B ≫ unstraighten B) (𝟙 (preserving B.op)) := by
  constructor
  · simpa only [unstraighten,straighten,Category.assoc,Iso.hom_inv_id_assoc] using
      (straightening_equivalence B).1
  · simpa only [unstraighten,straighten,Category.assoc,Category.id_comp,Iso.inv_hom_id] using
      (((straightening_equivalence B).2.comp_right (comparison B).hom).comp_left
        (comparison B).inv)

variable {S T R : SSet.{u}} (t : T ⟶ S)

/-- Reindexing here uses the nerve of enriched marked pullback. -/
def preservingPullback : preserving S.op ⟶ preserving T.op :=
  (comparison S).inv ≫ markedPullback t ≫ (comparison T).hom

theorem pullback_marked :
    (comparison S).hom ≫ preservingPullback t = markedPullback t ≫ (comparison T).hom := by
  rw [preservingPullback,Iso.hom_inv_id_assoc]

theorem pullback_id :
    AreHomotopic (preservingPullback (𝟙 B)) (𝟙 (preserving B.op)) := by
  simpa only [preservingPullback,Category.id_comp,Iso.inv_hom_id] using
    (((markedPullback_id B).comp_right (comparison B).hom).comp_left (comparison B).inv)

theorem pullback_comp (r : R ⟶ T) :
    AreHomotopic (preservingPullback t ≫ preservingPullback r) (preservingPullback (r ≫ t)) := by
  simpa only [preservingPullback,Category.assoc,Iso.hom_inv_id_assoc] using
    (((markedPullback_comp t r).comp_right (comparison R).hom).comp_left (comparison S).inv)

theorem pullback_unstraighten :
    AreHomotopic (unstraighten S ≫ preservingPullback t)
      (Straightening.restrict t ≫ unstraighten T) := by
  simpa only [unstraighten,Category.assoc,pullback_marked] using
    (marked_unstraighten t).comp_right (comparison T).hom

theorem pullback_straighten :
    AreHomotopic (preservingPullback t ≫ straighten T)
      (straighten S ≫ Straightening.restrict t) := by
  simpa only [preservingPullback,straighten,Category.assoc,Iso.hom_inv_id_assoc] using
    (marked_straighten t).comp_left (comparison S).inv

end RSTT.Grothendieck.HornLifts.Diagrams
