import CubicalReflection.Requests
import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidStandardSimplex

/-! The one-interval test remembers the varying base arrow, its source,
and the space of simultaneous choices over arbitrary simplicial contexts. -/
open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open SSet HigherToposTheory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace TinyInterval.Derived.Requests
open RSTT.Grothendieck.Dual RSTT.Grothendieck.HornLifts
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
variable {E B : SSet.{u}} (p : E ⟶ B)

abbrev arrows (B : SSet.{u}) := (coherentNerve.obj B).obj (op ⦋1⦌)

def toArrow (B : SSet.{u}) :
    arguments (embed.obj (coherentNerve.obj B)) 1 ⟶ arrows B :=
  (embed.obj _).map (Shape.chain_retract 1).choose.op ≫
    (inclusion.counit.app _).app (op ⦋1⦌)

/-- Restrict an ordinal groupoid parameter along its generating simplex. -/
def arrow (B : SSet.{u}) : arrows B ⟶ (ihom Δ[1]).obj B where
  app d := ↾fun x => SSet.yonedaEquiv (simplexToOrdinalGroupoid.app d.unop ≫ x)
  naturality d e i := by
    apply ConcreteCategory.hom_ext
    intro x
    change ordinalGroupoidNerve.obj d.unop ⟶ (ihom Δ[1]).obj B at x
    change SSet.yonedaEquiv
      (simplexToOrdinalGroupoid.app e.unop ≫ ordinalGroupoidNerve.map i.unop ≫ x) =
      ((ihom Δ[1]).obj B).map i (SSet.yonedaEquiv (simplexToOrdinalGroupoid.app d.unop ≫ x))
    rw [← Category.assoc, ← simplexToOrdinalGroupoid.naturality, Category.assoc]
    exact (SSet.yonedaEquiv_naturality i.unop _).symm

def edges (B : SSet.{u}) : arrows B ⊗ Δ[1] ⟶ B := (β_ _ _).hom ≫ uncurry (arrow B)

def reverse (B : SSet.{u}) : (arrows B).op ⊗ Δ[1] ⟶ B.op :=
  (arrows B).op ◁ (SSet.stdSimplex.opIso ⦋1⦌).inv ≫
    (show (arrows B).op ⊗ (Δ[1]).op ⟶ B.op from opFunctor.map (edges B))

abbrev context := pullback (opFunctor.map p) (ι₁ ≫ reverse B)
abbrev direction : context p ⟶ (arrows B).op := pullback.snd _ _

def request : Request (opFunctor.map p) (context p) where
  base := direction p ▷ Δ[1] ≫ reverse B
  target := pullback.fst _ _
  endpoint := by rw [ι₁_comp_assoc]; exact pullback.condition.symm

theorem op_rlp (h : (monomorphisms SSet).rlp p) :
    (monomorphisms SSet).rlp (opFunctor.map p) := by
  intro A C i hi
  have : Mono i := hi
  exact (opEquivalence.toAdjunction.hasLiftingProperty_iff i p).mp
    (h _ (inferInstanceAs (Mono (opEquivalence.functor.map i))))

abbrev source : (context p).op ⟶ arrows B :=
  opFunctor.map (direction p) ≫ (opFunctorCompOpFunctorIso.app (arrows B)).hom

abbrev vertical := Dependent.project (opFunctor.map (LocalLifts.display (request p))) (source p)

theorem vertical_rlp (hp : IsCocartesianFibration p) :
    (monomorphisms SSet).rlp (vertical p) := by
  apply Dependent.trivial
  apply op_rlp
  rw [← trivialKanFibrations_eq_rlp_monomorphisms]
  exact LocalLifts.display_trivial hp (request p)

open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

/-- A genuine Kan display, including the case with no choices. -/
theorem right_kan (hp : Fibration p) : IsReedyFibration (objects.map p) := by
  rw [← fib_iff, fibration_iff, ← trivialCofibrations_rlp]
  intro A C i hi
  have h : trivialCofibrations _ (i.app (op ⦋0⦌)) := by
    obtain ⟨a,b⟩ := (mem_trivialCofibrations_iff i).mp hi
    exact (mem_trivialCofibrations_iff _).mpr
      ⟨(SSet.modelCategoryQuillen.cofibration_iff _).mpr
        ((NatTrans.mono_iff_mono_app i).mp ((cof_iff i).mp a) _), (weak_iff _).mp b _⟩
  exact ((evaluationAdjunctionLeft SSet.{u} (op ⦋0⦌)).hasLiftingProperty_iff i p).mp
    (MorphismProperty.hasLiftingProperty_of_wfs _ _ h (mem_fibrations p))

theorem row_pass {n : ℕ} {U X : Cubes.{u}} (hp : Fibration p)
    (v : arguments U n ⟶ B) (b : X ⟶ U)
    (h : (monomorphisms SSet).rlp p) :
    (ReedyTest.test (U := U) (n := n) ⟨_,_,objects.map p,right_kan p hp,
      (evaluationAdjunctionLeft SSet.{u} (op ⦋0⦌)).homEquiv _ _ v⟩).passes b :=
  passes _ h v b

/-- Read the dependent sections back from a lift against the displayed
right extension. This forgets neither the parameter nor its higher cells. -/
def read {n : ℕ} {U X : Cubes.{u}} (hp : Fibration p) (v : arguments U n ⟶ B)
    (a : (Tiny.P n).obj X ⟶
      (ReedyTest.test (U := U) (n := n) ⟨_,_,objects.map p,right_kan p hp,
        (evaluationAdjunctionLeft SSet.{u} (op ⦋0⦌)).homEquiv _ _ v⟩).total) :
    arguments X n ⟶ E :=
  ((evaluationAdjunctionLeft SSet.{u} (op ⦋0⦌)).homEquiv _ _).symm
    ((inclusion.homEquiv _ _).symm (a ≫ pullback.fst _ _))

abbrev actual := LocalLifts.choices (opFunctor.map p)
abbrev combined := pullback.snd (terminal.from (actual p))
  (terminal.from (Dependent.total (opFunctor.map (LocalLifts.display (request p))) (source p))) ≫
    vertical p

abbrev toChoices := pullback.fst (terminal.from (actual p))
  (terminal.from (Dependent.total (opFunctor.map (LocalLifts.display (request p))) (source p)))

variable [InnerFibration p]

theorem full (hp : IsCocartesianFibration p) :
    (monomorphisms SSet).rlp (combined p) := by
  have := RSTT.Grothendieck.oppositeInner p
  obtain ⟨c⟩ := coherent_iff.mpr hp
  have h := choices_trivial c
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  exact (monomorphisms SSet).rlp.comp_mem _ _
    ((monomorphisms SSet).rlp.of_isPullback (.of_hasPullback _ _) h) (vertical_rlp p hp)

theorem kan : Fibration (combined p) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  by_cases hp : IsCocartesianFibration p
  · exact fun {_ _} i h => full p hp i (SSet.modelCategoryQuillen.J_le_monomorphisms _ h)
  intro A C i h
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at h
  obtain ⟨n,⟨j⟩⟩ := h
  constructor
  intro a b _
  exfalso
  obtain ⟨k,hk⟩ := exists_ne j
  let t := SSet.horn.ι j k hk ≫ a ≫ toChoices p
  let x := t.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)
  have := RSTT.Grothendieck.oppositeInner p
  exact hp (coherent_iff.mp ⟨choices x⟩)

def localTest : ReedyTest (embed.obj (coherentNerve.obj B)) 1 :=
  ⟨_,_,objects.map (combined p),right_kan _ (kan p),
    (evaluationAdjunctionLeft SSet.{u} (op ⦋0⦌)).homEquiv _ _ (toArrow B)⟩

theorem localPass (hp : IsCocartesianFibration p) {X : Cubes.{u}}
    (b : X ⟶ embed.obj (coherentNerve.obj B)) : (localTest p).test.passes b :=
  row_pass _ (kan p) (toArrow B) b (full p hp)

def chosen {X : Cubes.{u}} (a : power.obj X ⟶ (localTest p).test.total) :
    arguments X 1 ⟶ actual p := read _ (kan p) (toArrow B) a ≫ toChoices p

def selected {X : Cubes.{u}} (a : power.obj X ⟶ (localTest p).test.total)
    (x : (arguments X 1) _⦋0⦌) : Coherent p := by
  have := RSTT.Grothendieck.oppositeInner p
  exact choices ((chosen p a).app _ x)

theorem criterion {X : Cubes.{u}} (b : X ⟶ embed.obj (coherentNerve.obj B))
    (x : (X.obj (op (Shape.cube 0))) _⦋0⦌) :
    (localTest p).test.passes b ↔ IsCocartesianFibration p := by
  refine ⟨?_, fun h => localPass p h b⟩
  intro h
  obtain ⟨a,_⟩ := (localTest p).test.lift b h
  let t : (arguments X 1) _⦋0⦌ := (X.map (Shape.drop _).op).app _ x
  exact coherent_iff.mp ⟨selected p a t⟩

/-- The choice included in a transposed witness recovers the composition
condition, and turns any locally cocartesian edge into a global one. -/
theorem upgrade {X : Cubes.{u}} (w : X ⟶ Tiny.Witness 1 (localTest p).test.display)
    (x : (arguments X 1) _⦋0⦌) :
    RSTT.Grothendieck.Closed p ∧ ∀ e : Δ[1] ⟶ E, LocalEdge p e → IsCocartesianEdge p e := by
  let c := selected p (Tiny.untranspose 1 _ w) x
  exact ⟨closed c, fun _ => global c⟩

/-- Bind the actual relative horn and Rezk displays to the same family.
The one-interval condition remains a test, without any cocartesian input. -/
def three (h : Relative (coherentNerve.map p)) : Tests (embed.obj (coherentNerve.obj B)) :=
  ⟨(rezk _ h).test,(inner _ h).test,(localTest p).test⟩

theorem accepts (h : Relative (coherentNerve.map p)) {X : Cubes.{u}}
    (b : X ⟶ embed.obj (coherentNerve.obj B)) :
    (three p h).filter.accepts b ↔ (localTest p).test.passes b := by
  rw [Tests.classification]
  exact ⟨fun f => f.2.2,fun g => ⟨complete _ h b,horns _ h b,g⟩⟩

theorem detects (h : Relative (coherentNerve.map p)) {X : Cubes.{u}}
    (b : X ⟶ embed.obj (coherentNerve.obj B)) (x : (X.obj (op (Shape.cube 0))) _⦋0⦌) :
    (three p h).filter.accepts b ↔ IsCocartesianFibration p :=
  (accepts p h b).trans (criterion p b x)

theorem isIso (h : Relative (coherentNerve.map p)) (hp : IsCocartesianFibration p) :
    IsIso (three p h).filter.incl := by
  let j := (three p h).filter.incl
  obtain ⟨s,e⟩ := (accepts p h (𝟙 _)).mpr (localPass p hp _)
  refine ⟨s, ?_, e⟩
  apply (cancel_mono j).mp
  rw [Category.assoc]
  change _ ≫ s ≫ (three p h).filter.incl = _
  rw [e,Category.comp_id,Category.id_comp]

def restrictionIso (h : Relative (coherentNerve.map p)) (hp : IsCocartesianFibration p) :
    restrict.obj (three p h).filter.obj ≅ coherentNerve.obj B :=
  letI := isIso p h hp
  restrict.mapIso (asIso (three p h).filter.incl) ≪≫ asIso (inclusion.counit.app _)
end
end TinyInterval.Derived.Requests
