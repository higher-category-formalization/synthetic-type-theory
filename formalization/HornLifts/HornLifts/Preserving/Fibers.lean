import HornLifts.Preserving.Pullback
import HornLifts.Preserving.Equivalence
import HigherToposTheory.Chapter4.EquivalenceCoreAdjunction

/-! Homotopy fibers of unstraightening into the unrestricted diagram space. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts.Diagrams
open Higher MarkedSSet
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1400
set_option maxHeartbeats 145000

variable {B X Y Z K : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {r : Z ⟶ B}

open HomotopicalAlgebra MonoidalClosed Straightening
open scoped SSet.modelCategoryQuillen
attribute [local instance] funCat_quasicategory preserving_quasicategory

variable (B : SSet.{u}) (L : SSet.{u+1})

abbrev functorCore :=
  (equivalenceCore ((ihom L).obj (FunCat B))).toSSet

abbrev coreFunctor : functorCore B L ⟶ preservingCore B.op L :=
  equivalenceCoreMap ((ihom L).map (unstraighten B))

/-- The actual map of Kan cores into the quasicategory allowing all
maps of families, including maps failing the arrow test. -/
def coreToAll : functorCore B L ⟶ unrestrictedCore B.op L :=
  equivalenceCoreMap ((ihom L).map (unstraighten B ≫ wide B.op))

theorem coreToAll_eq : coreToAll B L = coreFunctor B L ≫ coreInclusion B.op L := by
  rw [coreToAll,Functor.map_comp]
  exact equivalenceCoreFunctor.map_comp _ _

theorem core_factor :
    ∃ p : SimplicialMappingPath.obj (coreToAll B L) ⟶ preservingCore B.op L,
      trivialKanFibrations p ∧ p ≫ coreInclusion B.op L =
        SimplicialMappingPath.target (coreToAll B L) := by
  have : ((ihom L).obj (FunCat B)).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : ((ihom L).obj (preserving B.op)).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (functorCore B L).KanComplex := equivalenceCore_kanComplex _
  have : (preservingCore B.op L).KanComplex := equivalenceCore_kanComplex _
  have e := (unstraighten_equiv B).functorSimplicialSet_postcomp L
  have h : simplicialGeometricWeakEquivalences (coreFunctor B L) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      e.hasSimplicialHomotopyInverse_equivalenceCoreMap
  rw [coreToAll_eq]
  exact path_factor _ _ h

variable {B L}

/-- A classifying diagram together with a comparison path in the
unrestricted core to the specified family. -/
abbrev choicesOver {T : SSet.{u+1}} (z : T ⟶ unrestrictedCore B.op L) :=
  pullback.snd (SimplicialMappingPath.target (coreToAll B L)) z

theorem choicesOver_iff {T : SSet.{u+1}} (z : T ⟶ unrestrictedCore B.op L) :
    trivialKanFibrations (choicesOver z) ↔
      ∀ t : T _⦋0⦌, Selected B.op L (z.app _ t) :=
  family_criterion _ (core_factor B L) z

variable (v : (unrestrictedCore B.op L) _⦋0⦌)

/-- The fiber is formed in spaces. Its path coordinate is an actual
one-simplex of the unrestricted core of diagrams. -/
abbrev classifierFiber :=
  pullback (SimplicialMappingPath.target (coreToAll B L))
    (SSet.const v : 𝟙_ SSet.{u+1} ⟶ unrestrictedCore B.op L)

theorem fiber_trivial (h : Selected B.op L v) :
    trivialKanFibrations (terminal.from (classifierFiber v)) :=
  comparison_trivial _ (core_factor B L) v h

theorem fiber_contractible (h : Selected B.op L v) :
    (classifierFiber v).KanComplex ∧ IsWeaklyContractible (classifierFiber v) :=
  comparison_contractible _ (core_factor B L) v h

theorem fiber_nonempty_iff :
    Nonempty ((classifierFiber v) _⦋0⦌) ↔ Selected B.op L v :=
  comparison_nonempty_iff _ (core_factor B L) v

/-- The unrestricted homotopy fiber is empty or a contractible Kan
complex, with the latter case determined by the edge test. -/
theorem classifier_fibers :
    (Selected B.op L v ∧ (classifierFiber v).KanComplex ∧
      IsWeaklyContractible (classifierFiber v)) ∨
    (¬ Selected B.op L v ∧ IsEmpty ((classifierFiber v) _⦋0⦌)) := by
  by_cases h : Selected B.op L v
  · exact .inl ⟨h,fiber_contractible v h⟩
  · exact .inr ⟨h,⟨fun x => h ((fiber_nonempty_iff v).mp ⟨x⟩)⟩⟩

end RSTT.Grothendieck.HornLifts.Diagrams
