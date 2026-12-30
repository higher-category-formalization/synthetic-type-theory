import CategoryUniverse.Univalence
import CategoryUniverse.Representation

/-! Compute the arrow constructed by directed univalence and compare
its action on the universal dependent family. -/
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.CategoryUniverse
open Simplicial.Transfer Simplicial.Transfer.Double Simplicial.Transfer.Reedy
open Simplicial.Split Simplicial.Families Simplicial.DirectedUniverse.Modal.Resolved
open World World.Categories Simplicial.DirectedUniverse.Modal.OpenCodes.Geometry
open RSTT.RezkComparison RSTT.Simplicial.Split.Classified
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option maxRecDepth 5100
open SSet HigherToposTheory.PresentableFibrations
open Grothendieck Grothendieck.HornLifts
namespace Interval
local instance (X : SmallQuasicategory.{u}) : X.1.Quasicategory := X.2
variable (a b : Val category.{u}) (v : (flatFunctions a b) _⦋0⦌)

def functorOf : (named a).1 ⟶ (named b).1 :=
  (functionSpaceVertexEquiv _ _).symm
    (((toCore (named a).1 (named b).1).app (op ⦋0⦌) v).val)

def edge : Edge (vertexOf a) (vertexOf b) :=
  rightMappingSpaceEdgeEquiv _ _ ((glue a b).app (op ⦋0⦌) (ULift.up v))

theorem computes_edge :
    (rowZero.map (Reedy.map (dua a b))) ≫ (comparison a b).hom =
      glue a b ≫ rightMappingSpaceToCylinderMappingFiber (vertexOf a) (vertexOf b) := by
  rw [computes,first,internal,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem beta : catInfinity.edgeToFunctor (edge a b v) = functorOf a b v := by
  obtain ⟨e,h⟩ := (catInfinity.edgeToFunctor_bijective (vertexOf a) (vertexOf b)).2 (functorOf a b v)
  have z : catInfinity.coreVertex (catInfinity.edgeToFunctor e) =
      (toCore (named a).1 (named b).1).app (op ⦋0⦌) v := by
    rw [h]
    exact Subtype.ext (Equiv.apply_symm_apply _ _)
  have w := catInfinity.rightMappingSpaceEdgeEquiv_coreToRightMappingSpace e
  rw [z] at w
  have eq : edge a b v = e := w
  exact (congrArg catInfinity.edgeToFunctor eq).trans h

theorem transport
    {g : pullback universal.{u}.projection (edgeEndpointPoint (SSet.yonedaEquiv.symm (edge a b v).edge) 0) ⟶
      pullback universal.{u}.projection (edgeEndpointPoint (SSet.yonedaEquiv.symm (edge a b v).edge) 1)}
    (hg : (IntervalCorrespondence.ofEdge universal.{u}.projection
      (SSet.yonedaEquiv.symm (edge a b v).edge)).IsAssociatedLeft g) :
    AreEquivalentFunctors g (Straightening.lift.map (functorOf a b v)) := by
  have h := universal_transport (edge a b v) hg
  rw [beta] at h
  exact h

end Interval
end
end RSTT.CategoryUniverse
