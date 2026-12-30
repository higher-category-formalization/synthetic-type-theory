import SpaceBridge.Encode
import HigherToposTheory.Chapter5.LocallySmallYoneda
import HigherToposTheory.Chapter5.StrictKanRectification
import HigherToposTheory.Chapter4.PointedMappingFiberComparison

/-! Compare the values of spaces-valued diagrams with the fibers of their pointed pullbacks. -/
open CategoryTheory Limits Opposite SSet MorphismProperty
open LeanFormalizations.Quasicategories LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial
open HigherToposTheory

namespace RSTT.Simplicial.SpaceBridge
open Transfer Transfer.Reedy DirectedUniverse
universe u v
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

abbrev L := SSet.uliftFunctor.{u+1,u}

theorem liftLeft {E B : SSet.{u}} {p : E ⟶ B} (hp : leftFibrations p) :
    leftFibrations (L.map p) := by
  apply (leftFibrations_iff_op_rightFibrations _).2
  change rightFibrations (L.map (SSet.opFunctor.map p))
  exact rightFibrations_ulift ((leftFibrations_iff_op_rightFibrations p).1 hp)

abbrev W := simplicialGeometricWeakEquivalences.{u}

theorem inverseWeak {E B : SSet.{u}} [E.KanComplex] [B.KanComplex] {f : E ⟶ B}
    (h : W f) : ∃ g : B ⟶ E, W g := by
  obtain ⟨g,hl,hr⟩ := (isIso_toKanHomotopyCategory_map_iff_of_kan f).mp
    (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ h)
  exact ⟨g,simplicialGeometricWeakEquivalences_of_homotopyInverse ⟨f,hr,hl⟩⟩

abbrev spec {B : SSet.{u+1}} (b : B ⟶ spaces.{u}) :=
  Over.mk (pullback.snd pointedSpacesProjection b)

theorem spec_left {B : SSet.{u+1}} (b : B ⟶ spaces.{u}) :
    leftFibrations (spec b).hom :=
  leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection

abbrev fiber {E B : SSet.{u}} (p : E ⟶ B) (s : B _⦋0⦌) :=
  pullback p (SSet.const s : Δ[0] ⟶ B)

theorem fiberKan {E B : SSet.{u}} {p : E ⟶ B} (h : leftFibrations p) (s : B _⦋0⦌) :
    (fiber p s).KanComplex := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  exact kanComplex_pullback_of_leftFibrations p h _

abbrev valueAt {K : SSet.{u+1}} (b : K ⟶ spaces.{u}) (s : K _⦋0⦌) :=
  spaces.vertexEquiv (b.app (op ⦋0⦌) s)

/-- The actual fiber of the standard classifier, with its value in HCFP's convention. -/
def atIso {K : SSet.{u+1}} (b : K ⟶ spaces.{u}) (s : K _⦋0⦌) :
    fiber (spec b).hom s ≅ pointedSpaceFiber (spaces.ofKan (valueAt b s)) :=
  let p := pointedSpacesProjection.{u}
  let a := (SSet.const s : Δ[0] ⟶ K)
  pullbackLeftPullbackSndIso p b a ≪≫ pullbackSymmetry p (a ≫ b) ≪≫
    eqToIso (congrArg (fun f => pullback f p) ((SSet.const_comp s b).trans
      (congrArg SSet.const (spaces.ofKan_vertexEquiv _)).symm))

def realizeValue {K : SSet.{u+1}} (b : K ⟶ spaces.{u}) (s : K _⦋0⦌) :
    L.obj (valueAt b s).obj ⟶ fiber (spec b).hom s :=
  liftedSpaceToPointedFiber (valueAt b s) ≫ (atIso b s).inv

theorem realizeValue_weak {K : SSet.{u+1}} (b : K ⟶ spaces.{u}) (s : K _⦋0⦌) :
    W (realizeValue b s) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences_of_homotopyInverse
      (liftedSpaceToPointedFiber_inverse _)) (simplicialGeometricWeakEquivalences.of_isIso _)

section Lift
variable {B E : SSet.{u}} (p : E ⟶ B) (s : B _⦋0⦌)

local instance liftLimits : PreservesFiniteLimits L.{u} := by
  unfold L SSet.uliftFunctor SimplicialObject.whiskering
  infer_instance

def point (s : B _⦋0⦌) : (L.obj B) _⦋0⦌ := ULift.up s

def liftFiber : L.obj (fiber p s) ≅ fiber (L.map p) (point s) := by
  let d := uliftStdIso.{u,u+1} ⦋0⦌
  have h : IsPullback (L.map (pullback.fst p (SSet.const s : Δ[0] ⟶ B)))
      (L.map (pullback.snd p (SSet.const s : Δ[0] ⟶ B)) ≫ d.hom) (L.map p)
      (SSet.const (point s) : Δ[0] ⟶ L.obj B) := by
    refine ((IsPullback.of_hasPullback p (SSet.const s : Δ[0] ⟶ B)).map L).of_iso
      (Iso.refl _) (Iso.refl _) d (Iso.refl _) (by simp) (by simp) (by simp) ?_
    ext i x
    rfl
  exact h.isoPullback

abbrev straight := smallLeftFibrationDiagram p

theorem straight_fiber (hp : leftFibrations p) :
    ∃ f : fiber p s ⟶ (valueAt (straight p) (point s)).obj, W f := by
  let b := straight p
  let z := point s
  let K := valueAt b z
  let : K.obj.KanComplex := K.property
  let : (L.obj K.obj).KanComplex := kanComplex_ulift _
  let : (fiber (spec b).hom z).KanComplex := fiberKan (spec_left b) z
  obtain ⟨g,hg⟩ := inverseWeak (realizeValue_weak b z)
  let f := smallLeftFibrationComparison p
  let t := (SSet.const z : Δ[0] ⟶ L.obj B)
  have h := (covariantHEquivalences_iff_geometric_vertexFibres f (liftLeft hp)
    (spec_left b)).mp (smallLeftFibrationComparison_covariantHEquivalence p hp) t
  let u₁ := (liftFiber p s).hom ≫ ((Over.pullback t).map f).left ≫ g
  let F := fullyFaithfulSSetULift.{u,u+1}
  refine ⟨F.preimage u₁, (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u,u+1} _).mp ?_⟩
  rw [F.map_preimage]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso (liftFiber p s).hom)
    (simplicialGeometricWeakEquivalences.comp_mem _ _ h hg)
end Lift

end
end RSTT.Simplicial.SpaceBridge
