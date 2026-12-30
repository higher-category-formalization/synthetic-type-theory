import Straightening.ClassifierAction
import Straightening.EnrichedHomotopy
import HigherToposTheory.Chapter1.EnrichedQuillenAdjunctions

/-! # Base change for the classifier on the full projective nerve -/

open CategoryTheory MonoidalCategory MonoidalClosed HomotopicalAlgebra Limits Opposite
  SSet HigherToposTheory
open HigherToposTheory.StrictSimplicialDiagrams HigherToposTheory.NativeCoherentOpposite
open HigherToposTheory.RestrictionEquivalence HigherToposTheory.MarkedSimplicialPresheafDiagram
open scoped Simplicial

noncomputable section
universe u
namespace RSTT.Grothendieck.Straightening.Strictification
open Enriched Parametric
set_option backward.isDefEq.respectTransparency false
attribute [local instance] absoluteModel MarkedSSet.sharpOrdinaryEnrichment kanQuillenModelCategory
attribute [local instance] sharpDiagramOrdinaryEnrichment diagramModel
attribute [local instance] uliftEnrichment prodEnrichment

namespace Parametric

abbrev Bif := BifibrantObject MarkedSSet.{u}

def actual {I : Type (u+1)} [EnrichedCategory SSet.{u} I]
    (F : EnrichedFunctor SSet.{u} I Values.{u}) :
    EnrichedFunctor SSet.{u} I Bif.{u} where
  obj x := ⟨(F.obj x).obj, (F.obj x).property.2⟩
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp

def returnValue : EnrichedFunctor SSet.{u} Bif.{u} Values.{u} where
  obj x := ⟨x.obj, trivial, x.property⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp X Y Z := by
    change eComp SSet.{u} _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} _ _ _
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]

theorem roundtrip {I : Type (u+1)} [EnrichedCategory SSet.{u} I]
    (F : EnrichedFunctor SSet.{u} I Values.{u}) :
    (actual F).comp _ returnValue = F := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun x y => ?_)
  change (F.map x y ≫ 𝟙 _) ≫ 𝟙 _ = _
  rw [Category.comp_id, Category.comp_id]

def absoluteTensors : EnrichedModelTensors SSet.{u} MarkedSSet.{u} :=
  MarkedSSet.sharpEnrichedTensors.enrichedModelTensors MarkedSSet.sharpEnrichedCotensors
    (MarkedSSet.sharpEnrichedTensors_isModelCompatible ambient.cof ambient.weak)

theorem homotopy {I : Type (u+1)} [EnrichedCategory SSet.{u} I]
    (F G : EnrichedFunctor SSet.{u} I Values.{u})
    (q : ∀ x, (F.obj x).obj ⟶ (G.obj x).obj)
    (hq : ∀ x, WeakEquivalence (q x))
    (hn : ∀ x y, F.map x y ≫ eHomWhiskerLeft SSet.{u} (F.obj x).obj (q y) =
      G.map x y ≫ eHomWhiskerRight SSet.{u} (q x) (G.obj y).obj) :
    AreHomotopic (induce F) (induce G) := by
  have h : AreHomotopic (induce (actual F)) (induce (actual G)) :=
    enriched_homotopy absoluteTensors (actual F) (actual G) q hq hn
  have r := h.comp_right (induce returnValue)
  rwa [← induce_comp, ← induce_comp, roundtrip, roundtrip] at r

theorem via_uncurry {A K C : SSet.{u}} [C.Quasicategory]
    (f g : A ⟶ functorSimplicialSet K C)
    (h : AreHomotopic (uncurry f) (uncurry g)) : AreHomotopic f g := by
  have : (functorSimplicialSet K C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have h' := (areLeftHomotopic_curry_iff (uncurry f) (uncurry g)).mpr
    ((areHomotopic_iff_areLeftHomotopic _ _).mp h)
  rw [curry_uncurry, curry_uncurry] at h'
  exact (areHomotopic_iff_areLeftHomotopic _ _).mpr h'

end Parametric

/-- Any enriched projective replacement of restriction gives the
ordinary base change of the classifier on the entire projective nerve. -/
theorem classifier_naturality {S T : SSet.{u}} (t : T ⟶ S)
    (Q : Replacement S T)
    (q : ∀ X, (Q.obj X).obj ⟶ (diagramPullback t).obj X.obj)
    (hq : ∀ X, trivialFibrations (Diagrams T) (q X))
    (hn : ∀ X Y, Q.map X Y ≫ eHomWhiskerLeft SSet.{u} (Q.obj X).obj (q Y) =
      (diagramPullback t).map X.obj Y.obj ≫
        eHomWhiskerRight SSet.{u} (q X) ((diagramPullback t).obj Y.obj)) :
    AreHomotopic (mapPresentation Q ≫ classifier T)
      (classifier S ≫ (pre (lift.map (opFunctor.map t))).app catInfinity) := by
  apply via_uncurry
  rw [lhs_eq, rhs_eq]
  exact ((homotopy (lhs Q) (rhs t) (pointMap t Q q) (point_weak t Q q hq)
    (point_natural t Q q hn)).comp_right valueIso.hom).comp_left (inputs S T)

end RSTT.Grothendieck.Straightening.Strictification
