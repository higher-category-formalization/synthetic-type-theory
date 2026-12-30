import CategoryUniverse.OrdinaryProof
import HornLifts.Preserving.Classification
import HornLifts.Preserving.Restricted
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison

/-! Restricting the external comparison on the row of split diagrams. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.CategoryUniverse.Diagrams
open Grothendieck HornLifts.Diagrams
open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2400
set_option maxHeartbeats 155000

variable (B : SSet.{u}) (L : SSet.{u+1})

/-- Forget preservation in the externally defined comparison. -/
def toAll : functors B ⟶ unrestricted B.op :=
  transfer B ≫ (HornLifts.Diagrams.comparison B).hom ≫ wide B.op

abbrev sourceCore := (equivalenceCore ((ihom L).obj (functors B))).toSSet

abbrev sourceChange : sourceCore B L ⟶ functorCore B L :=
  equivalenceCoreMap ((ihom L).map
    (Diagrams.comparison (Straightening.lift.obj B)).hom)

instance : IsIso (sourceChange B L) :=
  inferInstanceAs (IsIso (equivalenceCoreFunctor.map ((ihom L).map
    (Diagrams.comparison (Straightening.lift.obj B)).hom)))

def toAllCore : sourceCore B L ⟶ unrestrictedCore B.op L :=
  equivalenceCoreMap ((ihom L).map (toAll B))

theorem toAllCore_eq : toAllCore B L = sourceChange B L ≫ coreToAll B L := by
  have eq : toAll B = (Diagrams.comparison (Straightening.lift.obj B)).hom ≫
      HornLifts.Diagrams.unstraighten B ≫ wide B.op := by
    simp only [toAll,transfer,HornLifts.Diagrams.unstraighten,Category.assoc]
  rw [toAllCore,eq,CategoryTheory.Functor.map_comp]
  exact equivalenceCoreFunctor.map_comp _ _

def rowSquare : Arrow.mk (toAllCore B L) ⟶ Arrow.mk (coreToAll B L) :=
  Arrow.homMk (sourceChange B L) (𝟙 _) ((toAllCore_eq B L).symm.trans
    (Category.comp_id _).symm)

abbrev rowPaths := SimplicialMappingPath.map (rowSquare B L)

instance : IsIso (rowPaths B L) := by
  have : IsIso (rowSquare B L).left := inferInstanceAs (IsIso (sourceChange B L))
  have : Mono (rowSquare B L).right := inferInstanceAs (Mono (𝟙 (unrestrictedCore B.op L)))
  have : Fibration (rowSquare B L).right :=
    inferInstanceAs (Fibration (𝟙 (unrestrictedCore B.op L)))
  exact path_iso _

theorem rowPaths_target : rowPaths B L ≫ SimplicialMappingPath.target (coreToAll B L) =
    SimplicialMappingPath.target (toAllCore B L) :=
  (SimplicialMappingPath.map_target (rowSquare B L)).trans (Category.comp_id _)

theorem rowPaths_path : rowPaths B L ≫ SimplicialMappingPath.path (coreToAll B L) =
    SimplicialMappingPath.path (toAllCore B L) := by
  refine (SimplicialMappingPath.map_path (rowSquare B L)).trans ?_
  change _ ≫ (ihom _).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id,Category.comp_id]
  rfl

variable {B L} {T : SSet.{u+1}} (z : T ⟶ unrestrictedCore B.op L)

abbrev rowChoices := pullback.snd (SimplicialMappingPath.target (toAllCore B L)) z

/-- Change the presentation of the classifier without changing the path
or the parameter. Neither the parameter nor the diagram needs to pass
the selection criterion. -/
def changeChoices :
    pullback (SimplicialMappingPath.target (toAllCore B L)) z ⟶
    pullback (SimplicialMappingPath.target (coreToAll B L)) z :=
  pullback.map _ _ _ _ (rowPaths B L) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id,rowPaths_target]) (by rw [Category.id_comp,Category.comp_id])

instance : IsIso (changeChoices z) := by unfold changeChoices; infer_instance

theorem changeChoices_over : changeChoices z ≫ choicesOver z = rowChoices z := by
  unfold changeChoices choicesOver rowChoices pullback.map
  rw [pullback.lift_snd,Category.comp_id]

theorem changeChoices_fst :
    changeChoices z ≫ pullback.fst _ z = pullback.fst _ z ≫ rowPaths B L := by
  unfold changeChoices pullback.map
  rw [pullback.lift_fst]

theorem changeChoices_path :
    changeChoices z ≫ pullback.fst _ z ≫ SimplicialMappingPath.path (coreToAll B L) =
      pullback.fst _ z ≫ SimplicialMappingPath.path (toAllCore B L) := by
  rw [← Category.assoc,changeChoices_fst,Category.assoc,rowPaths_path]

theorem changeChoices_source :
    changeChoices z ≫ pullback.fst _ z ≫ SimplicialMappingPath.source (coreToAll B L) =
      pullback.fst _ z ≫ SimplicialMappingPath.source (toAllCore B L) ≫ sourceChange B L := by
  rw [← Category.assoc,changeChoices_fst,Category.assoc]
  exact congrArg (pullback.fst _ z ≫ ·) (SimplicialMappingPath.map_source (rowSquare B L))

theorem rowChoices_iff :
    trivialKanFibrations (rowChoices z) ↔ ∀ t : T _⦋0⦌, Selected B.op L (z.app _ t) := by
  rw [← choicesOver_iff,← changeChoices_over]
  exact trivialKanFibrations.cancel_left_of_respectsIso _ _

/-- The comparison from the split diagram row to the independent
geometric space of lifts. -/
abbrev toLifts := changeChoices z ≫ compareFibers z

theorem toLifts_over : toLifts z ≫ liftsOver z = rowChoices z := by
  rw [toLifts,Category.assoc,compareFibers_over,changeChoices_over]

theorem toLifts_path :
    toLifts z ≫ pullback.fst _ z ≫ SimplicialMappingPath.path (coreInclusion B.op L) =
      pullback.fst _ z ≫ SimplicialMappingPath.path (toAllCore B L) := by
  rw [toLifts,Category.assoc,compareFibers_path,changeChoices_path]

theorem toLifts_weak : simplicialGeometricWeakEquivalences (toLifts z) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _) (compareFibers_weak z)

theorem toLifts_source :
    toLifts z ≫ pullback.fst _ z ≫ SimplicialMappingPath.source (coreInclusion B.op L) =
      pullback.fst _ z ≫ SimplicialMappingPath.source (toAllCore B L) ≫
        sourceChange B L ≫ coreFunctor B L := by
  rw [toLifts,Category.assoc,compareFibers_source,← Category.assoc _ _ (coreFunctor B L),
    ← Category.assoc _ _ (coreFunctor B L),changeChoices_source,Category.assoc,Category.assoc]

theorem row_factor (B : SSet.{u}) (L : SSet.{u+1}) :
    ∃ p : SimplicialMappingPath.obj (toAllCore B L) ⟶ preservingCore B.op L,
      trivialKanFibrations p ∧ p ≫ coreInclusion B.op L =
        SimplicialMappingPath.target (toAllCore B L) := by
  obtain ⟨p,hp,w⟩ := core_factor B L
  exact ⟨rowPaths B L ≫ p,trivialKanFibrations.comp_mem _ _
    (trivialKanFibrations.of_isIso _) hp,by rw [Category.assoc,w,rowPaths_target]⟩

abbrev rowFiber (f : L ⟶ unrestricted B.op) :=
  comparisonFiber (toAllCore B L) (diagramPoint f)

/-- Lifting a diagram through the externally defined row comparison is
equivalent to the strict preservation test on its arrows. -/
theorem rowFiber_iff (f : L ⟶ unrestricted B.op) :
    Nonempty ((rowFiber f) _⦋0⦌) ↔ ∃! g : L ⟶ preserving B.op, g ≫ wide B.op = f :=
  (comparison_nonempty_iff _ (row_factor B L) _).trans (diagramPoint_iff f)

theorem rowFiber_contractible {f : L ⟶ unrestricted B.op}
    (h : Nonempty ((rowFiber f) _⦋0⦌)) :
    (rowFiber f).KanComplex ∧ IsWeaklyContractible (rowFiber f) :=
  comparison_contractible _ (row_factor B L) _
    ((comparison_nonempty_iff _ (row_factor B L) _).mp h)

/-- Reindex on the preserving side using actual marked pullback, then
include into the unrestricted presentation over the smaller base. -/
theorem toAll_natural {A : SSet.{u}} (j : A ⟶ B) :
    AreHomotopic (transfer B ≫ (HornLifts.Diagrams.comparison B).hom ≫
        preservingPullback j ≫ wide A.op)
      (change (Straightening.lift.map j) ≫ toAll A) := by
  simpa only [toAll,Category.assoc,← Category.assoc
    (HornLifts.Diagrams.comparison B).hom (preservingPullback j),pullback_marked] using
    (marked_natural j).comp_right ((HornLifts.Diagrams.comparison A).hom ≫ wide A.op)

open RSTT.Simplicial.Transfer.Double RSTT.Simplicial.SpaceBridge

/-- A split diagram in the vertically discrete parameter L. -/
abbrev Code (B : SSet.{u}) (L : SSet.{u+1}) :=
  Hom (Transport.context L) (diagrams (Straightening.lift.obj B))

/-- Evaluate as a family of category names on the product, then transpose. -/
def readCode (s : Code B L) : L ⟶ Straightening.FunCat B :=
  MonoidalClosed.curry (Elements.names _ (ev _ s))

theorem readCode_eq (s : Code B L) :
    readCode s = Transport.row s ≫ (Diagrams.comparison (Straightening.lift.obj B)).hom := by
  rw [readCode,← evaluates,MonoidalClosed.curry_uncurry]

theorem readCode_toAll (s : Code B L) :
    Transport.row s ≫ toAll B =
      readCode s ≫ HornLifts.Diagrams.unstraighten B ≫ wide B.op := by
  simp only [readCode_eq,toAll,transfer,HornLifts.Diagrams.unstraighten,Category.assoc]

variable {f : L ⟶ slice B.op} {s s' : Code B L}

/-- The criterion on a diagram in the ambient marked slice detects
exactly those represented by a split family on the product. -/
theorem code_iff (f : L ⟶ slice B.op) :
    (∃ s : Code B L, Represents f (readCode s)) ↔ Allowed f := by
  rw [← represents_iff]
  constructor
  · rintro ⟨s,h⟩
    exact ⟨_,h⟩
  · rintro ⟨d,h⟩
    obtain ⟨s,e⟩ := Transport.liftRow (X := diagrams (Straightening.lift.obj B))
      (d ≫ (Diagrams.comparison (Straightening.lift.obj B)).inv)
    exact ⟨s,by rw [readCode_eq,e,Category.assoc,Iso.inv_hom_id,Category.comp_id]; exact h⟩

theorem code_unique (h : Represents f (readCode s)) (k : Represents f (readCode s')) :
    AreHomotopic (Transport.row s) (Transport.row s') := by
  simpa only [readCode_eq,Category.assoc,Iso.hom_inv_id,Category.comp_id] using
    (h.unique k).comp_right (Diagrams.comparison (Straightening.lift.obj B)).inv

theorem code_substitute (h : Represents f (readCode s)) (i : T ⟶ L) :
    Represents (i ≫ f) (readCode (B := B) (L := T) (s.comp (onContext i))) := by
  rw [readCode_eq]
  change Represents (i ≫ f) ((i ≫ Transport.row s) ≫ _)
  rw [Category.assoc,← readCode_eq]
  exact h.precomp i

theorem code_reindex {A : SSet.{u}} (h : Represents f (readCode s)) (j : A ⟶ B) :
    ∃ g : L ⟶ preserving B.op, g ≫ forgetToSlice B.op = f ∧
      Represents (g ≫ preservingPullback j ≫ forgetToSlice A.op)
        (readCode (B := A) (L := L) ((precompose (Straightening.lift.map j)).comp s)) := by
  obtain ⟨g,e,k⟩ := h.reindex j
  refine ⟨g,e,?_⟩
  rw [readCode_eq]
  change Represents _ ((Transport.row s ≫ change (Straightening.lift.map j)) ≫ _)
  rw [Category.assoc,comparison_natural,← Category.assoc (Transport.row s),← readCode_eq]
  exact k

open LeanFormalizations.Quasicategories (arrowEndpoint)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)

abbrev projectionRow (B : SSet.{u}) (L : SSet.{u+1}) :=
  (equivalenceCore ((ihom L).obj (unrestricted B.op))).ι

/-- A single split family on the product suffices for all parameters.
The comparison in the unrestricted diagram core is an actual interval
path. The parameter need not be a Kan complex. -/
theorem familyCode_iff :
    (∃ (a : Code B (L ⊗ T)) (p : T ⟶ SimplicialMappingPath.paths (unrestrictedCore B.op L)),
      uncurry (p ≫ arrowEndpoint _ 0 ≫ projectionRow B L) =
        readCode a ≫ HornLifts.Diagrams.unstraighten B ≫ wide B.op ∧
      p ≫ arrowEndpoint _ 1 = z) ↔
      ∀ t : T _⦋0⦌, Selected B.op L (z.app _ t) := by
  constructor
  · rintro ⟨a,p,h,rfl⟩ t
    apply selected_step (evaluatedEdge (p.app _ t))
    change Selected B.op L ((p ≫ arrowEndpoint _ 0).app _ t)
    unfold Selected
    unfold projectionRow at h
    rw [diagramOf_app,Category.assoc p,h]
    apply (wide_iff _).mp
    let j := CartesianMonoidalCategory.lift (𝟙 L) (SSet.const t)
    have eq : (j ≫ readCode a ≫ HornLifts.Diagrams.unstraighten B) ≫ wide B.op =
        j ≫ readCode a ≫ HornLifts.Diagrams.unstraighten B ≫ wide B.op := by
      simp only [Category.assoc]
    exact ⟨_,eq,fun _ e => (cancel_mono _).mp (e.trans eq.symm)⟩
  · intro h
    obtain ⟨k,hk⟩ := exists_section_of_trivialKanFibrations ((rowChoices_iff z).mpr h)
    let F := toAllCore B L
    let w := k ≫ pullback.fst (SimplicialMappingPath.target F) z
    let i := (equivalenceCore ((ihom L).obj (functors B))).ι
    obtain ⟨a,e⟩ := Transport.liftRow (X := diagrams (Straightening.lift.obj B))
      (uncurry (w ≫ SimplicialMappingPath.source F ≫ i))
    refine ⟨a,w ≫ SimplicialMappingPath.path F,?_,?_⟩
    · have m : F ≫ projectionRow B L = i ≫ (ihom L).map (toAll B) :=
        equivalenceCoreMap_ι _
      rw [← readCode_toAll,e,← uncurry_natural_right]
      simp only [Category.assoc,← m]
      rw [← Category.assoc (SimplicialMappingPath.path F),
        SimplicialMappingPath.path_initial,Category.assoc (SimplicialMappingPath.source F)]
    · rw [Category.assoc]
      change (k ≫ pullback.fst _ z) ≫ SimplicialMappingPath.target F = z
      rw [Category.assoc,pullback.condition,← Category.assoc]
      exact (congrArg (· ≫ z) hk).trans (Category.id_comp _)

end RSTT.CategoryUniverse.Diagrams
