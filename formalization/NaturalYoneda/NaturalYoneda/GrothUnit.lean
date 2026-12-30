import TwistedHCFP.Laws
import HorizontalSections
import CoherentYoneda.Representing
import LeanFormalizations.Quasicategories.EdgeTransport

/-!
# The §8 action on the unit of a representable

The input is the image of the literal identity of the original point slice.
Only the source diagram is representable. The output is in the actual
classifier fiber over the value of an arbitrary presheaf.
-/

open CategoryTheory Limits MonoidalCategory Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial

namespace RSTT.Simplicial.GrothUnit
open RSTT.TwistedTransfer
open SpaceBridge SpaceBridge.Transport Transfer Transfer.Reedy DirectedUniverse
open Transfer.Double Families Split DiagramTransport
open RSTT.YonedaBridge
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200

local notation "p" => pointedSpacesProjection
local notation "hp" => leftFibrations_pointedSpacesProjection
local notation "J(" x ")" => printedYonedaPresheaf x

variable {A : SSet.{u}} (x : A _⦋0⦌)
  (F : SSet.uliftFunctor.{u+1,u}.obj A.op ⟶ spaces.{u}) {T : SSet.{u+1}}

/-- The input to the action, before forgetting its index. -/
def unitPoint : (Δ[0] : SSet.{u+1}) ⟶ pullback p J(x) :=
  printedYonedaStrictIdentity x ≫ printedYonedaStrictToPullback x

theorem unitPoint_projection :
    unitPoint x ≫ pullback.snd p J(x) = SSet.const (printedYonedaEvaluationVertex x) := by
  rw [unitPoint, Category.assoc, printedYonedaStrictToPullback_projection,
    printedYonedaStrictIdentity_projection]

abbrev valuePoint : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u} :=
  SSet.const (F.app (op ⦋0⦌) (printedYonedaEvaluationVertex x))

abbrev valueFiber := pullback p (valuePoint x F)

theorem target :
    unitPoint x ≫ diagramSourceProjection p J(x) ≫ F = valuePoint x F := by
  rw [← Category.assoc, diagramSourceProjection, unitPoint_projection, SSet.const_comp, valuePoint]

/-- Evaluate a section on the classified representable at the original identity. -/
def atUnit :
    sectionSpace p (diagramSourceProjection p J(x) ≫ F) ⟶ valueFiber x F :=
  pointSectionEvaluation p (diagramSourceProjection p J(x) ≫ F) (unitPoint x) ≫
    eqToHom (congrArg (fun d : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u} ↦ pullback p d) (target x F))

/-- The HCFP transformation prism evaluated on the unit. -/
def evaluate : diagramRightMappingSpace J(x) F ⟶ valueFiber x F :=
  diagramRightMappingToSections p J(x) F hp ≫ atUnit x F

/-- Evaluate a whole family of sections by inserting the unit in the first slot. -/
theorem atUnit_fst (s : T ⟶ sectionSpace p (diagramSourceProjection p J(x) ≫ F)) :
    s ≫ atUnit x F ≫ pullback.fst p (valuePoint x F) =
      CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) ≫
        unitPoint x ▷ T ≫ (sectionSpaceHomEquiv p _ T s).val := by
  rw [atUnit, Category.assoc, pullback_fst_after_point_cast p (target x F),
    pointSectionEvaluation_fst_eq_family]

/-- The exact endpoint formula for any simplicial family of transformations.
The lift belongs to the full right mapping space, before restriction to T. -/
theorem evaluate_fst (q : T ⟶ diagramRightMappingSpace J(x) F) :
    q ≫ evaluate x F ≫ pullback.fst p (valuePoint x F) =
      CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) ≫
        unitPoint x ▷ T ≫ (pullback p J(x) ◁ q) ≫
          MonoidalClosed.uncurry (SSet.ι₁ ≫ diagramRightMappingPrismLift p J(x) F hp) := by
  rw [evaluate, Category.assoc, ← Category.assoc q, atUnit_fst,
    diagramRightMappingToSections_family]

section Interpretation

variable (a b : Hom (context (SSet.uliftFunctor.{u+1,u}.obj A.op)) Spaces.{u})
  (ha : row a = J(x) ≫ encodeSpaces) (hb : row b = F ≫ encodeSpaces)

/-- The action of the open §8 term, evaluated in the same fiber. -/
def interpreted (ha : row a = J(x) ≫ encodeSpaces) (hb : row b = F ≫ encodeSpaces) :
    diagramRightMappingSpace J(x) F ⟶ valueFiber x F :=
  GrothAction.interpreted a b J(x) F ha hb ≫ atUnit x F

include ha hb in
/-- The comparison takes place inside the fiber, with all parameters retained. -/
theorem comparison :
    Nonempty (SSet.Homotopy (evaluate x F) (interpreted x F a b ha hb)) := by
  obtain ⟨h⟩ := GrothAction.original a b J(x) F ha hb
  exact ⟨SSet.RelativeMorphism.Homotopy.postcomp h
    (SSet.RelativeMorphism.botEquiv.symm (atUnit x F))
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)⟩

end Interpretation

end
end RSTT.Simplicial.GrothUnit
