import TwistedHCFP.Triangle
import CoherentYoneda.LiftFamily

/-! On the original complete Segal space, use a parameterized family of
actual maps to compare the two spaces of sections. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.TwistedTransfer
open YonedaBridge
open Simplicial.SpaceBridge Simplicial.Split Simplicial.Split.Representable
open MonoidalClosed
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500
namespace Family
open Pair HigherToposTheory.WeakExponentialLimit.Dugger

variable {X Z : BisimplicialSet.{u}} (a b : Vertex X) (h : IsCompleteSegalSpaceSpec X)

include h in
theorem row : W (rowEval a b) := by
  let : (horizontalColumn X (op ⦋0⦌)).Quasicategory := row_category h
  rw [rowEval,representableLeftMapEvaluation,pointUndercategorySectionEvaluation,pointSectionEvaluation]
  let w := simplicialGeometricWeakEquivalences.{u}
  exact w.comp_mem _ _ (w.comp_mem _ _
    (HorizontalSections.join (leftFibrations_joinExtensionsProjection _) (source a))
    (w.of_isIso _)) (w.of_isIso _)

include h in
/-- A horizontal family which presents all maps also presents all vertical
maps. Here both uses of the Yoneda theorem pass through the transfer. -/
theorem vertical (F : Pair.Family a b (probeSpace a b))
    (e : F.horizontal = (presentation a b).hom) : W F.vertical := by
  let := probeKan a b h
  let w := simplicialGeometricWeakEquivalences.{u}
  have r : W (rowLeg a b) := w.comp_mem _ _ (row a b h) (fromLeft_weak a b h.1)
  have d : W (bisimplicialDiagonal.map F.atUnit) := by
    apply w.of_precomp (Axes.horizontal (probeSpace a b)) _
      (Axes.horizontal_weak (groupoid _).1)
    rw [← F.parametric.2,e]
    exact w.comp_mem _ _ (w.of_isIso _) r
  apply w.of_postcomp _ (cssLeg a b) (css_weak a b h)
  rw [F.parametric.1]
  exact w.comp_mem _ _ (groupoid _).2 d

/-- Change the parameter axis without inverting a Yoneda evaluation. -/
def along (F : Pair.Family a b (probeSpace a b)) (e : F.horizontal = (presentation a b).hom) :
    k.obj (maps a b) ≅ k.obj (sections a b) :=
  let := probeKan a b h
  (invert _ (opLift_weak (vertical a b h F e))).symm ≪≫
    invert _ (opLift_weak (groupoid (sections a b)).2) ≪≫
    (invert _ (opLift_weak (Axes.horizontal_weak (groupoid (sections a b)).1))).symm ≪≫
    k.mapIso (presentation a b)

theorem square (F : Pair.Family a b (probeSpace a b)) (e : F.horizontal = (presentation a b).hom) :
    (along a b h F e).hom ≫ k.map (rowLeg a b) = k.map (cssLeg a b) := by
  let := probeKan a b h
  let i := invert _ (opLift_weak (vertical a b h F e))
  let j := invert _ (opLift_weak (Axes.horizontal_weak (groupoid (sections a b)).1))
  apply (cancel_epi i.hom).mp
  change i.hom ≫ (i.inv ≫ k.map (Axes.vertical (probeSpace a b)) ≫
    j.inv ≫ k.map (presentation a b).hom) ≫ _ = k.map F.vertical ≫ _
  rw [Category.assoc,i.hom_inv_id_assoc,Category.assoc,Category.assoc,
    ← CategoryTheory.Functor.map_comp,← e,F.parametric.2,← CategoryTheory.Functor.map_comp,
    F.parametric.1,CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]
  change _ ≫ j.inv ≫ j.hom ≫ _ = _
  rw [j.inv_hom_id_assoc]

theorem unique (F G : Pair.Family a b (probeSpace a b))
    (e : F.horizontal = (presentation a b).hom)
    (d : G.horizontal = (presentation a b).hom) : along a b h F e = along a b h G d := by
  apply Iso.ext
  have r : W (rowLeg a b) := simplicialGeometricWeakEquivalences.comp_mem _ _
    (row a b h) (fromLeft_weak a b h.1)
  exact (cancel_mono (invert _ (opLift_weak r)).hom).mp
    ((square a b h F e).trans (square a b h G d).symm)

@[reassoc] theorem inputs (F : Pair.Family a b (probeSpace a b)) (e : F.horizontal = (presentation a b).hom) :
    (along a b h F e).hom ≫ k.map (rowEval a b) ≫
        toKanHomotopyCategory.map (align (Q := Q X) (source a) (source b)).hom =
      (transferred a b h).hom ≫ (Pair.input a b h).hom := by
  let j := invert _ (opLift_weak (fromLeft_weak a b h.1))
  have t := square a b h F e
  rw [cssLeg,rowLeg,CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp] at t
  have s : (along a b h F e).hom ≫ k.map (rowEval a b) =
      (k.map (Representable.evaluation a b) ≫ k.map (fromOrdered a b)) ≫ j.inv := by
    apply (cancel_mono j.hom).mp
    rw [Category.assoc,Category.assoc _ j.inv,j.inv_hom_id,Category.comp_id]
    exact t
  rw [← Category.assoc,s,Category.assoc,Category.assoc]
  rfl


/-- The comparison proceeds via actual maps, row evaluation and the
enriched unit calculation. This identifies the inverse of the transferred
evaluation with the map induced by the curried twisted-arrow diagram. -/
theorem transfer (F : Pair.Family a b (probeSpace a b)) (e : F.horizontal = (presentation a b).hom) :
    letI : (Q X).op.Quasicategory := opCategory h
    (transferred a b h).inv ≫ (along a b h F e).hom ≫ k.map (rowEval a b) ≫
      toKanHomotopyCategory.map (align (Q := Q X) (source a) (source b)).hom ≫
      (Mapping.value (opVertex a) (opVertex b)).hom ≫
      (Mapping.evaluation (opVertex a) (opVertex b)).inv =
    (Pair.input a b h).hom ≫ toKanHomotopyCategory.map (Mapping.action (opVertex a) (opVertex b)) := by
  let : (Q X).op.Quasicategory := opCategory h
  erw [inputs_assoc a b h F e]
  rw [Iso.inv_hom_id_assoc, Mapping.inverse]

theorem realized :
    letI : (Q X).op.Quasicategory := opCategory h
    ∃! l : k.obj (maps a b) ≅ k.obj (sections a b),
      (∃ (F : Pair.Family a b (probeSpace a b)) (e : F.horizontal = (presentation a b).hom),
        l = along a b h F e) ∧
      (transferred a b h).inv ≫ l.hom ≫ k.map (rowEval a b) ≫
        toKanHomotopyCategory.map (align (Q := Q X) (source a) (source b)).hom ≫
        (Mapping.value (opVertex a) (opVertex b)).hom ≫
        (Mapping.evaluation (opVertex a) (opVertex b)).inv =
      (Pair.input a b h).hom ≫ toKanHomotopyCategory.map (Mapping.action (opVertex a) (opVertex b)) := by
  let : (Q X).op.Quasicategory := opCategory h
  obtain ⟨F,e⟩ := existsComparison a b h
  refine ⟨along a b h F e,⟨⟨F,e,rfl⟩,transfer a b h F e⟩,?_⟩
  rintro _ ⟨⟨G,d,rfl⟩,_⟩
  exact unique a b h G F d e

end Family

end
end RSTT.TwistedTransfer
