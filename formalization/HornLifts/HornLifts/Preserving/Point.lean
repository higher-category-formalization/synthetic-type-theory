import HornLifts.Preserving.Fibers

/-! The homotopy fiber on a specified input diagram. -/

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

open MonoidalClosed

local instance unit_kan : (𝟙_ SSet.{u}).KanComplex := by
  apply (kanComplex_iff_hornFilling _).2
  intro n i f
  let h := CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u})
  exact ⟨h.from _, h.hom_ext _ _⟩

variable {L : SSet.{u+1}}

/-- Regard an arbitrary diagram as a point in the space of diagrams. -/
def diagramPoint (f : L ⟶ unrestricted B) : (unrestrictedCore B L) _⦋0⦌ :=
  SSet.unitHomEquiv _ ((bijective_comp_equivalenceCore_ι _ (𝟙_ SSet.{u+1})).2
    (curry (fst L _ ≫ f))).choose

theorem diagramPoint_eq (f : L ⟶ unrestricted B) : diagramOf B L (diagramPoint f) = f := by
  let g := curry (fst L (𝟙_ SSet.{u+1}) ≫ f)
  let k := ((bijective_comp_equivalenceCore_ι _ (𝟙_ SSet.{u+1})).2 g).choose
  have t : k ≫ (equivalenceCore ((ihom L).obj (unrestricted B))).ι = g :=
    ((bijective_comp_equivalenceCore_ι _ (𝟙_ SSet.{u+1})).2 g).choose_spec
  change diagramOf B L (k.app _ PUnit.unit) = f
  rw [diagramOf_app,t]
  unfold g
  rw [uncurry_curry,← Category.assoc,lift_fst,Category.id_comp]

theorem diagramPoint_iff (f : L ⟶ unrestricted B) :
    Selected B L (diagramPoint f) ↔ ∃! g : L ⟶ preserving B, g ≫ wide B = f := by
  rw [wide_iff,Selected,diagramPoint_eq]

theorem pointed_fiber (f : L ⟶ unrestricted B.op) :
    Nonempty ((classifierFiber (diagramPoint f)) _⦋0⦌) ↔
      ∃! g : L ⟶ preserving B.op, g ≫ wide B.op = f :=
  (fiber_nonempty_iff _).trans (diagramPoint_iff f)

/-- Simultaneous object and arrow test in the ambient slice. On the
unrestricted presentation, all comparison paths remain in the same
component, so the test gives a contractible homotopy fiber. -/
theorem ambient_fiber (f : L ⟶ slice B.op) :
    Allowed f ↔ ∃! g : L ⟶ unrestricted B.op,
      g ≫ fullInclusion B.op = f ∧ Nonempty ((classifierFiber (diagramPoint g)) _⦋0⦌) ∧
      (classifierFiber (diagramPoint g)).KanComplex ∧
      IsWeaklyContractible (classifierFiber (diagramPoint g)) := by
  constructor
  · intro h
    obtain ⟨g,hg,_⟩ := (unrestricted_iff f).mpr h.1
    have t : Selected B.op L (diagramPoint g) := by
      unfold Selected
      rw [diagramPoint_eq,hg]
      exact h.2
    exact ⟨g,⟨hg,(fiber_nonempty_iff _).mpr t,fiber_contractible _ t⟩,
      fun y hy => (cancel_mono _).mp (hy.1.trans hg.symm)⟩
  · rintro ⟨g,⟨rfl,hn,_⟩,_⟩
    obtain ⟨d,hd,_⟩ := (pointed_fiber g).mp hn
    exact ⟨unrestricted_vertices _,(wide_iff g).mp
      ⟨d,hd,fun _ e => (cancel_mono _).mp (e.trans hd.symm)⟩⟩

theorem restricted_fiber {f : L ⟶ unrestricted B.op} {T : SSet.{u+1}}
    (h : Nonempty ((classifierFiber (diagramPoint f)) _⦋0⦌)) (i : T ⟶ L) :
    trivialKanFibrations (terminal.from (classifierFiber (diagramPoint (i ≫ f)))) := by
  obtain ⟨d,rfl,_⟩ := (pointed_fiber f).mp h
  apply fiber_trivial
  apply (diagramPoint_iff _).mpr
  exact ⟨i ≫ d,Category.assoc ..,fun _ e =>
    (cancel_mono _).mp (e.trans (Category.assoc _ _ _).symm)⟩

end RSTT.Grothendieck.HornLifts.Diagrams
