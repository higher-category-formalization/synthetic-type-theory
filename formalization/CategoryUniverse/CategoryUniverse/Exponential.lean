import CategoryUniverse.Restriction
import ModalUniverses.CatExponent
import SpaceFamilies.Vertical
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence

/-! The interpreted function type, with its actual flat counit. -/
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
set_option maxHeartbeats 135000
set_option maxRecDepth 5100

private theorem pass {X Y : BisimplicialSet.{u}} (e : X ≅ Y)
    {K L : BisimplicialSet.{u}} (i : K ⟶ L)
    (h : IsReedyTrivialFibration ((pre i).app Y)) :
    IsReedyTrivialFibration ((pre i).app X) := by
  have t : CategoryTheory.Arrow.mk ((pre i).app X) ≅ CategoryTheory.Arrow.mk ((pre i).app Y) :=
    CategoryTheory.Arrow.isoMk ((ihom L).mapIso e) ((ihom K).mapIso e) ((pre i).naturality e.hom)
  rw [isReedyTrivialFibration_iff_rlp_monomorphisms] at *
  exact ((MorphismProperty.monomorphisms _).rlp.arrow_mk_iso_iff t).mpr h

theorem of_iso {X Y : BisimplicialSet.{u}} (e : X ≅ Y) (h : IsCompleteSegalSpaceSpec Y) :
    IsCompleteSegalSpaceSpec X := by
  obtain ⟨r,s,t⟩ := (a25 Y).mp h
  refine (a25 X).mpr ⟨?_,pass e _ s,pass e _ t⟩
  exact (isReedyFibration_iff_isReedyFibrant_of_isTerminal terminalIsTerminal
    (e.hom ≫ Limits.terminal.from Y)).mp
    (isReedyFibration_comp (isReedyFibration_of_isIso _) ((isReedyFibration_iff_isReedyFibrant_of_isTerminal
      terminalIsTerminal (Limits.terminal.from Y)).mpr r))

variable (A B : SSet.{u}) [A.Quasicategory] [B.Quasicategory]
abbrev exp := Double.power (nerve A) (nerve B)
abbrev compare := Simplicial.SpaceFamilies.Power.comparison (nerve A) (nerve B)

omit [A.Quasicategory] in
theorem complete_exp : IsCompleteSegalSpaceSpec (Reedy.obj (exp A B)) :=
  of_iso (compare A B) (Exponent.complete _ (Categories.complete B))

def read : rowZero.obj (Reedy.obj (exp A B)) ⟶ (ihom A).obj B :=
  rowZero.map (compare A B).hom ≫
    restrict (Reedy.obj (nerve A)) (Reedy.obj (nerve B)) ≫
      (pre (row A).inv).app _ ≫ (ihom A).map (row B).hom

theorem faithful : SSet.categoricalEquivalences (read A B) := by
  apply SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
  apply SSet.categoricalEquivalences.comp_mem _ _ (restrict_equivalence (Categories.fibrant A)
    (Categories.complete B))
  have e : IsIso ((pre (row A).inv).app (rowZero.obj (Reedy.obj (nerve B)))) := by
    refine ⟨⟨(pre (row A).hom).app _,?_,?_⟩⟩
    · rw [← NatTrans.comp_app,← pre_map,CategoryTheory.Iso.hom_inv_id,pre_id]; rfl
    · rw [← NatTrans.comp_app,← pre_map,CategoryTheory.Iso.inv_hom_id,pre_id]; rfl
  exact SSet.categoricalEquivalences.of_isIso _

omit [A.Quasicategory] in
theorem rezk_exp :
    Nonempty (interpretation (complete_exp A B).1.1 (Internal.rezkForm baseForm)).Value :=
  (rezk_iff _).mpr (complete_exp A B)

omit [A.Quasicategory] in
theorem display : Fib (terminalMap (exp A B)) :=
  (CodesModel.closed _ (complete_exp A B).1.1).d.ok

abbrev actualFunctions := rowZero.obj (Reedy.obj (resolution (exp A B) (display A B)).total)

open RSTT.FlatComparison
def toCore : actualFunctions A B ⟶ SSet.equivalenceCoreFunctor.obj ((ihom A).obj B) :=
  coreLift (ResolvedCore.space _) (Reedy.map (actual (exp A B) (display A B))) ≫
    SSet.equivalenceCoreFunctor.map (read A B)

theorem toCore_weak : simplicialGeometricWeakEquivalences (toCore A B) := by
  have : (rowZero.obj (Reedy.obj (exp A B))).Quasicategory :=
    (complete_exp A B).1.quasicategory_rowZero
  have : ((ihom A).obj B).Quasicategory := quasicategory_ihom _ _
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ (actual_core _ _ (complete_exp A B))
    (simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences (faithful A B)))

end
end RSTT.CategoryUniverse
