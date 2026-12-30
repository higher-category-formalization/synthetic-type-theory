import LeanFormalizations.Quasicategories.KappaRightExactUniverse
import LeanFormalizations.Quasicategories.MappingSpaceDuality
import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter2.RightMappingComparison
import HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# Changing variance and universe in the input of the printed Yoneda map

All the identifications here are isomorphisms of simplicial sets. In
particular taking opposites changes the simplicial coordinates as well as
the order of the two endpoints.
-/

open CategoryTheory Limits Opposite
open LeanFormalizations.Quasicategories HigherToposTheory
open scoped Simplicial

namespace RSTT.YonedaBridge
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

abbrev U := SSet.uliftFunctor.{u+1,u}
abbrev O := SSet.opFunctor.{u} ⋙ U.{u}

def liftRight {A : SSet.{u}} (x y : A _⦋0⦌) :
    U.obj (LeanFormalizations.Quasicategories.rightMappingSpace x y) ≅
      HigherToposTheory.rightMappingSpace (C := U.obj A) (ULift.up x) (ULift.up y) := by
  let F := SSet.uliftFunctor.{u+1,u}
  let : PreservesLimitsOfShape WalkingCospan F := by
    unfold F SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  let p := leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ A)
  let q := (SSet.const x : (Δ[0] : SSet.{u}) ⟶ A)
  let p' := leftJoinExtensionsProjection (SSet.const (ULift.up y) : (Δ[0] : SSet.{u+1}) ⟶ F.obj A)
  let q' := (SSet.const (ULift.up x) : (Δ[0] : SSet.{u+1}) ⟶ F.obj A)
  let k := pullback.map (F.map p) (F.map q) p' q'
    (uliftPointOvercategoryIso.{u,u+1} y).hom (uliftStdIso.{u,u+1} ⦋0⦌).hom (𝟙 _)
    (by rw [Category.comp_id]; exact (uliftPointOvercategoryIso_projection y).symm)
    (by rw [Category.comp_id]; ext d z; rfl)
  exact PreservesPullback.iso F p q ≪≫ asIso k ≪≫ (HigherToposTheory.rightMappingSpaceIso _ _).symm

def align {Q : SSet.{u}} (x y : Q _⦋0⦌) :
    O.obj (leftMappingSpace y x) ≅ HigherToposTheory.rightMappingSpace (C := U.obj Q.op)
      (ULift.up (SSet.opObjEquiv.symm x)) (ULift.up (SSet.opObjEquiv.symm y)) :=
  U.mapIso (leftMappingSpaceOpIso y x) ≪≫ liftRight _ _

theorem opLift_weak {S T : SSet.{u}} {f : S ⟶ T} (h : simplicialGeometricWeakEquivalences f) :
    simplicialGeometricWeakEquivalences (O.map f) :=
  (simplicialGeometricWeakEquivalences_ulift_iff _).2
    ((simplicialGeometricWeakEquivalences_opFunctor_map_iff _).2 h)

end
end RSTT.YonedaBridge
