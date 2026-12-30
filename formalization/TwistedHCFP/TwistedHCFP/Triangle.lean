import TwistedHCFP.Embedding
import CoherentYoneda.Induced

/-! Compare the actual map with restriction at the very same identity.
The codomain comparison comes from a path of entire diagrams. -/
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
namespace Mapping
variable {A : SSet.{u}} [A.Quasicategory] (x y : A _⦋0⦌)

abbrev fiber := Interval.hom (TwistedTransfer.yoneda A) (ULift.up x) (ULift.up y)
abbrev action := Interval.act (TwistedTransfer.yoneda A) (ULift.up x) (ULift.up y)

def move : toKanHomotopyCategory.obj (fiber x y) ≅ toKanHomotopyCategory.obj (Printed.codomain x y) :=
  let : ((ihom (U.obj A.op)).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  Classical.choose (Interval.triangle (natural A) (ULift.up x) (ULift.up y))

theorem induced : toKanHomotopyCategory.map (action x y) ≫ (move x y).hom =
    toKanHomotopyCategory.map (Printed.induced x y) := by
  let : ((ihom (U.obj A.op)).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact Classical.choose_spec (Interval.triangle (natural A) (ULift.up x) (ULift.up y))

def evaluation : toKanHomotopyCategory.obj (fiber x y) ≅
    toKanHomotopyCategory.obj (printedYonedaValueFiber x y) :=
  move x y ≪≫ invert _ (Recovery.evaluate x y)

def value : toKanHomotopyCategory.obj (Printed.domain x y) ≅
    toKanHomotopyCategory.obj (printedYonedaValueFiber x y) :=
  invert _ (DiagramEndpoint.value x y)

theorem value_hom : (value x y).hom = printedYonedaOriginalRightMappingValueComparison x y :=
  printedYonedaRightMappingToSections_value_comparison x y

theorem atIdentity :
    toKanHomotopyCategory.map (action x y) ≫ (evaluation x y).hom =
      (value x y).hom := by
  rw [evaluation,Iso.trans_hom,← Category.assoc,induced,invert_hom,← Functor.map_comp]
  rfl

theorem inverse :
    (value x y).hom ≫ (evaluation x y).inv = toKanHomotopyCategory.map (action x y) := by
  rw [← atIdentity,Category.assoc,Iso.hom_inv_id,Category.comp_id]

end Mapping

end
end RSTT.TwistedTransfer
