import CategoryUniverse.Diagrams

/-! Comparison of the two unstraightenings on the whole functor category
and on the total space of each decoded family. -/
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
open Straightening
variable (B : SSet.{u})

abbrev functors := source (Straightening.lift.obj B)

def transfer : functors B ⟶ Cocart B :=
  (comparison _).hom ≫ unstraightenFunctor B

theorem equivalence : SimplicialMap.IsCategoricalEquivalence (transfer B) :=
  (SimplicialMap.IsCategoricalEquivalence.of_isIso (comparison _).hom).comp
    (unstraighten_equivalence B)

def back : Cocart B ⟶ functors B := straightenFunctor B ≫ (comparison _).inv

theorem inverse :
    AreHomotopic (transfer B ≫ back B) (𝟙 (functors B)) ∧
    AreHomotopic (back B ≫ transfer B) (𝟙 (Cocart B)) := by
  constructor
  · simpa only [transfer,back,Category.assoc,Category.id_comp,Iso.hom_inv_id] using
      (((straightening_equivalence B).1.comp_right
        (comparison (Straightening.lift.obj B)).inv).comp_left
        (comparison (Straightening.lift.obj B)).hom)
  · rw [back,transfer,Category.assoc,Iso.inv_hom_id_assoc]
    exact (straightening_equivalence B).2

/-- Evaluation of a coded diagram on the actual small base. -/
abbrev indexed := Simplicial.SpaceBridge.Transport.context (Straightening.lift.obj B)

variable (f : Hom (indexed B) codes.{u})

def index := Elements.names _ f

def vertex : (functors B) _⦋0⦌ :=
  (comparison (Straightening.lift.obj B)).inv.app (op ⦋0⦌)
    ((functorSimplicialSetVertexEquiv _ _).symm (index B f))

theorem computes :
    (transfer B).app (op ⦋0⦌) (vertex B f) = result B (index B f) := by
  unfold transfer vertex
  rw [NatTrans.comp_app]
  exact congrArg ((unstraightenFunctor B).app (op ⦋0⦌))
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (comparison (Straightening.lift.obj B)).inv_hom_id (op ⦋0⦌)) _)

def projection := Elements.drop f ≫ (Elements.coordinates (Straightening.lift.obj B)).inv

theorem internal_classification : Nonempty (Comparison (projection B f) (index B f)) := by
  have s : IsPullback (𝟙 _) (projection B f) (Elements.drop f)
      (Elements.coordinates (Straightening.lift.obj B)).hom :=
    IsPullback.of_horiz_isIso ⟨by rw [projection,Category.id_comp,Category.assoc,
      Iso.inv_hom_id,Category.comp_id]⟩
  rw [index,Elements.compute]
  exact (Elements.classified f).baseChange s

/-- A map preserving cocartesian edges between the actual output and
the split dependent sum over the original indexing simplicial set. -/
theorem total_comparison :
    ∃ g : MapOver (Straightening.lift.map (output (index B f))) (projection B f),
      SimplicialMap.IsCategoricalEquivalence g.hom := by
  let c := (compare_covariant (result_classifies B (index B f))).some
  let d := (internal_classification B f).some
  exact ⟨between c d,between_equivalence c d⟩

end Diagrams
end
end RSTT.CategoryUniverse
