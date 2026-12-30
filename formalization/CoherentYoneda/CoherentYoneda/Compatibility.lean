import CoherentYoneda.Transfer
import CoherentYoneda.LiftFamily

/-! A comparison by restriction of a universal family, followed by the actual row evaluation. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial

namespace RSTT.YonedaBridge
open Simplicial.SpaceBridge
open Simplicial.Split Simplicial.Split.Representable
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
namespace Pair
variable {X : BisimplicialSet.{u}} (a b : Vertex X) (h : IsCompleteSegalSpaceSpec X)

open HigherToposTheory.WeakExponentialLimit.Dugger

/-- This comparison goes through a family of actual maps. Neither
endpoint evaluation nor its inverse defines any of the four legs. -/
def viaFamily (F : Family a b (probeSpace a b)) (e : F.horizontal = (presentation a b).hom) :
    k.obj (maps a b) ≅ k.obj (sections a b) :=
  let := probeKan a b h
  (invert _ (opLift_weak (verticalEquivalence a b h F e))).symm ≪≫
    invert _ (opLift_weak (groupoid (sections a b)).2) ≪≫
    (invert _ (opLift_weak (Axes.horizontal_weak (groupoid (sections a b)).1))).symm ≪≫
    k.mapIso (presentation a b)

theorem viaFamily_square (F : Family a b (probeSpace a b)) (e : F.horizontal = (presentation a b).hom) :
    (viaFamily a b h F e).hom ≫ k.map (rowLeg a b) = k.map (cssLeg a b) := by
  let := probeKan a b h
  let i := invert _ (opLift_weak (verticalEquivalence a b h F e))
  let j := invert _ (opLift_weak (Axes.horizontal_weak (groupoid (sections a b)).1))
  apply (cancel_epi i.hom).mp
  change i.hom ≫ (i.inv ≫ k.map (Axes.vertical (probeSpace a b)) ≫
    j.inv ≫ k.map (presentation a b).hom) ≫ _ = k.map F.vertical ≫ _
  rw [Category.assoc,i.hom_inv_id_assoc,Category.assoc,Category.assoc,
    ← CategoryTheory.Functor.map_comp,← e,F.parametric.2,← CategoryTheory.Functor.map_comp,
    F.parametric.1,CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]
  change _ ≫ j.inv ≫ j.hom ≫ _ = _
  rw [j.inv_hom_id_assoc]

@[reassoc] theorem viaFamily_input (F : Family a b (probeSpace a b)) (e : F.horizontal = (presentation a b).hom) :
    (viaFamily a b h F e).hom ≫ k.map (rowEval a b) ≫
        toKanHomotopyCategory.map (align (Q := Q X) (source a) (source b)).hom =
      (transferred a b h).hom ≫ (input a b h).hom := by
  let j := invert _ (opLift_weak (fromLeft_weak a b h.1))
  have t := viaFamily_square a b h F e
  rw [cssLeg,rowLeg,CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp] at t
  have s : (viaFamily a b h F e).hom ≫ k.map (rowEval a b) =
      (k.map (Representable.evaluation a b) ≫ k.map (fromOrdered a b)) ≫ j.inv := by
    apply (cancel_mono j.hom).mp
    rw [Category.assoc,Category.assoc _ j.inv,j.inv_hom_id,Category.comp_id]
    exact t
  rw [← Category.assoc,s,Category.assoc,Category.assoc]
  rfl

/-- The uncurried comparison through the actual sections computes the
induced map of the decoded embedding. -/
theorem compatible (F : Family a b (probeSpace a b)) (e : F.horizontal = (presentation a b).hom) :
    letI : (Q X).op.Quasicategory := opCategory h
    (transferred a b h).inv ≫ (viaFamily a b h F e).hom ≫ k.map (rowEval a b) ≫
      toKanHomotopyCategory.map (align (Q := Q X) (source a) (source b)).hom ≫
      (Printed.value (opVertex a) (opVertex b)).hom ≫
      (Printed.classify (opVertex a) (opVertex b)).inv ≫ (commonOutput a b).inv =
    (input a b h).hom ≫ toKanHomotopyCategory.map (newMap a b) := by
  let : (Q X).op.Quasicategory := opCategory h
  erw [viaFamily_input_assoc a b h F e]
  have t := transfer a b h
  simp only [output,Iso.trans_hom,Iso.symm_hom,Category.assoc] at t
  exact t

end Pair

end
end RSTT.YonedaBridge
