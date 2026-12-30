import CategoryUniverse.Transfer
import CategoryUniverse.Univalence

/-! Flat classification as an equivalence of types. Use the same
resolution on the internal exponential and on the Reedy interpretation
of the marked nerve. -/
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
open Grothendieck Grothendieck.HornLifts
open Simplicial.Split.External
open Simplicial.SpaceBridge
namespace Diagrams
open RSTT.FlatComparison
open Straightening
open scoped SSet.modelCategoryQuillen
variable (B : SSet.{u})

abbrev raw := diagrams (Straightening.lift.obj B)
abbrev rawFib : Fib (terminalMap (raw B)) := (internal (Straightening.lift.obj B)).d.ok
abbrev flat := resolution (raw B) (rawFib B)

def classify : rowZero.obj (Reedy.obj (flat B).total) ⟶
    SSet.equivalenceCoreFunctor.obj (Cocart B) :=
  coreLift (ResolvedCore.space _) (Reedy.map (actual (raw B) (rawFib B))) ≫
    SSet.equivalenceCoreFunctor.map (transfer B)

theorem weak : simplicialGeometricWeakEquivalences (classify B) := by
  have : (functors B).Quasicategory := (complete (Straightening.lift.obj B)).1.quasicategory_rowZero
  have := cocart_quasicategory B
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (actual_core _ _ (complete _))
    (simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
        (equivalence B).categoricalEquivalences))

abbrev families := Categories.nerve (SSet.equivalenceCoreFunctor.obj (Cocart B))

theorem families_space : GroupoidAxes.GroupoidalCSS (Reedy.obj (families B)) := by
  have := cocart_quasicategory B
  have : (SSet.equivalenceCoreFunctor.obj (Cocart B)).KanComplex :=
    kanComplex_equivalenceCore _
  unfold families Categories.nerve
  rw [External.Native.presented]
  exact GroupoidAxes.Coherent.groupoidal _

theorem families_fib : Fib (terminalMap (families B)) :=
  (CodesModel.closed _ (families_space B).1.1.1).d.ok

theorem extend :
    ∃ g : Hom (flat B).total (families B), rowZero.map (Reedy.map g) =
      classify B ≫ (row _).inv := by
  obtain ⟨f,h⟩ := extendRow (ResolvedCore.space (flat B)).1.1.1 (families_space B).1
    (classify B ≫ (row _).inv)
  exact ⟨External.Native.read f,by rw [External.Native.read_map]; exact h⟩

def unstraighten := (extend B).choose

theorem computes_flat : rowZero.map (Reedy.map (unstraighten B)) ≫
    (row _).hom = classify B := by
  rw [unstraighten,(extend B).choose_spec,Category.assoc,Iso.inv_hom_id,Category.comp_id]

open Simplicial.Split.Parameter RSTT.FlatCriterion.Internal

theorem classification :
    Nonempty (equivalent (carrier (Flat.fibrant (flat B))) (carrier (families_fib B))
      (act _ _ (unstraighten B))).Value := by
  apply (equivalent_iff _ _ _).mpr
  refine (GroupoidAxes.levelwise_iff (ResolvedCore.space (flat B)) (families_space B) _).mpr ?_
  rw [unstraighten,(extend B).choose_spec]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ (weak B)
    (simplicialGeometricWeakEquivalences.of_isIso _)

end Diagrams
end
end RSTT.CategoryUniverse
