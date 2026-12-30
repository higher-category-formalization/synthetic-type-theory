import ModalUniverses.DiagramTransfer
import ModalUniverses.YonedaReading
import SpaceFamilies.Vertical
import FlatCriterion

/-! Internal equivalence witnesses for the two maps of space diagrams.
Exponentiating the actual displays before taking their fibers works
even when the diagram shape is not Reedy fibrant. -/
open CategoryTheory Limits MonoidalCategory MonoidalClosed
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.CategoryUniverse
open Simplicial.Transfer Simplicial.Transfer.Double Simplicial.Transfer.Reedy
open Simplicial.Split Simplicial.Families Simplicial.DirectedUniverse.Modal.Resolved
open World
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option maxRecDepth 5100
namespace SpaceTransfer
open Simplicial.DirectedUniverse Simplicial.UniverseExtension Simplicial.Families.Universe
open Simplicial.Split.Parameter RSTT.FlatCriterion.Internal
open Simplicial.SpaceFamilies.Power
open World.CodesModel.Diagrams

theorem post {E B : Double.{u}} (C : Double.{u}) {p : Hom E B} (h : Fib p) :
    Fib (postAt C p) := by
  have e : CategoryTheory.Arrow.mk (Reedy.map (postAt C p)) ≅
      CategoryTheory.Arrow.mk ((ihom (Reedy.obj C)).map (Reedy.map p)) := by
    refine CategoryTheory.Arrow.isoMk (comparison C E) (comparison C B) ?_
    change (comparison C E).hom ≫ (ihom (Reedy.obj C)).map (Reedy.map p) =
      Reedy.map (postAt C p) ≫ (comparison C B).hom
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right,MonoidalClosed.uncurry_natural_left]
    simp only [comparison,MonoidalClosed.uncurry_curry]
    ext i j z
    rfl
  apply (isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp _).mpr
  exact (reedyGeneratingTrivialCofibrations.rlp.arrow_mk_iso_iff e).mpr
    ((isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp _).mp (ihom_fibration _ h))

theorem sections {E B C : Double.{u}} {p : Hom E B} (h : Fib p) (a : Hom C B) :
    Fib (terminalMap (Sections.obj p a)) := by
  apply (isReedyFibration_iff_isReedyFibrant_of_isTerminal terminalObj _).mpr
  apply (Reedy.fibrant _).mpr
  have v := (horns_iff _).mpr ((hornTest _).mpr (post C h))
  exact (horns_iff (Sec.drop (postAt C p) (Sections.name a))).mp
    (horns.pull (Simplicial.Families.Universe.pullback (postAt C p) (Sections.name a)) v)

variable {C : Double.{u+1}} (F G : Hom C Spaces.{u})

theorem arrow : Fib (terminalMap (arrows F G)) :=
  sections Action.arrow_fib _

theorem functions : Fib (terminalMap (transformations F G)) :=
  sections (pull_fibration _ _ Maps.endpoints_fib) _

theorem natural :
    Nonempty (equivalent (carrier (arrow F G)) (carrier (functions F G))
      (act _ _ (components F G))).Value := by
  let names : Bool → Hom C Spaces.{u} := fun i => if i then G else F
  exact (equivalent_iff _ _ _).mpr (World.CodesModel.Diagrams.Internal.transfer names false true)

variable (x : Hom Simplicial.Split.terminal.{u+1} C)

theorem maps : Fib (terminalMap (Yoneda.maps x F)) := sections generic_left.1 _

theorem value : Fib (terminalMap (Yoneda.values x F)) := by
  have h := pull_fibration pointed (Yoneda.point x F) generic_left.1
  apply (isReedyFibration_iff_isReedyFibrant_of_isTerminal terminalObj _).mpr
  exact (isReedyFibration_iff_isReedyFibrant_of_isTerminal
    (IsTerminal.ofUniqueHom (fun X => express (Simplicial.Split.forget (dataOf X))) (by
      intro X f
      ext i j x
      exact Subsingleton.elim (α := PUnit) _ _)) _).mp h

theorem yoneda :
    Nonempty (equivalent (carrier (maps F x)) (carrier (value F x))
      (act _ _ (Yoneda.evaluate x F))).Value :=
  (equivalent_iff _ _ _).mpr (Yoneda.equivalence x F)

end SpaceTransfer
end
end RSTT.CategoryUniverse
