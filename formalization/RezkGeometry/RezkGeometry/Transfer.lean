import RezkGeometry.Rays

/-! Proof transfer of both implications of RS 10.10. -/
open CategoryTheory CategoryTheory.Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial
namespace RSTT.Simplicial.Split.Classified
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open RSTT.RezkComparison RSTT.RezkComparison.Fillers
open Pasting External
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {X W V : Double.{u}} (h : IsReedyFibrant (obj X))

open Internal

def Section {A D : Double.{u}} (p : Hom A D) := ∃ s : Hom D A, p.comp s = Hom.id _

theorem sections {A D E F : Double.{u}} {p : Hom A D} {q : Hom E F}
    (c : Comparison p q) (v : Section p) : Section q := by
  obtain ⟨s,r⟩ := v
  refine ⟨c.source.hom.comp (s.comp c.target.inv),Hom.ext fun z => ?_⟩
  exact (c.comm _).symm.trans ((congrArg c.target.hom.app (Hom.at r _)).trans (c.target.right _))

theorem value_iff {Y : FamilyAt W} : Nonempty Y.Value ↔ Section Y.projection :=
  ⟨fun ⟨v⟩ => ⟨graph v,rfl⟩,fun ⟨s,r⟩ => ⟨⟨(fresh Y.forget).map.comp s,
    ((fresh Y.forget).pull s).lies.trans (congrArg Y.name.comp r)⟩⟩⟩

theorem all_arrows : Valid h (allData Free.X) ↔ Section (Pasting.Finite.edge X) :=
  (all_test h).trans (value_iff.trans ⟨sections (edgeComparison h),sections (edgeComparison h).symm⟩)

theorem sectionOfTriv {A D : Double.{u}} {p : Hom A D} (v : Triv p) : Section p := by
  rw [Triv, isReedyTrivialFibration_iff_rlp_monomorphisms] at v
  have q : CommSq (initial.to (obj A)) (initial.to (obj D)) (map p) (𝟙 _) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  obtain ⟨s⟩ := ((v (initial.to (obj D)) inferInstance).sq_hasLift q).exists_lift
  let i : Hom D (dataOf (obj D)) := raw (Functor.currying.counitIso.inv.app (diagram D))
  refine ⟨(extract s.l).comp i, Hom.ext fun {m n} x => ?_⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app s.fac_right (op ⦋m⦌))
    (op ⦋n⦌)) x

/-- A section of the edge projection suffices because evaluation at the
source of the underlying arrow is then a retract of the source test. -/
theorem factor {A D E : Double.{u}} {p : Hom A D} {q : Hom D E}
    (r : Section p) (v : Triv (q.comp p)) : Triv q := by
  obtain ⟨s,e⟩ := r
  rw [Triv, isReedyTrivialFibration_iff_rlp_monomorphisms] at v ⊢
  intro U V i hi
  constructor
  intro a b sq
  have j : map s ≫ map p = 𝟙 _ := congrArg map e
  have k : CommSq (a ≫ map s) i (map (q.comp p)) b := by
    constructor
    change (a ≫ map s) ≫ map p ≫ map q = _
    rw [Category.assoc,← Category.assoc (map s),j,Category.id_comp,sq.w]
  obtain ⟨z⟩ := ((v i hi).sq_hasLift k).exists_lift
  exact CommSq.HasLift.mk' ⟨z.l ≫ map p,by rw [← Category.assoc,z.fac_left,Category.assoc,j,Category.comp_id],
    by rw [Category.assoc]; exact z.fac_right⟩

abbrev Group (X : Double.{u}) := IsGroupoid (rowZero.obj (obj X)).HomotopyCategory

include h in
theorem edge_group (c : IsCompleteSegalSpaceSpec (obj X)) :
    Section (Pasting.Finite.edge X) ↔ Group X := by
  have e := kanComplex_iff_quasicategory_and_isGroupoid (rowZero.obj (obj X))
  constructor
  · intro r
    have p : Triv ((Pasting.Finite.first X).comp (Pasting.Finite.edge X)) := by
      rw [Pasting.Finite.source_edge]
      exact (Pasting.Finite.source_iff c.1).mpr c.2
    have t := (Pasting.Finite.first_iff X).mp (factor r p)
    exact (e.mp (Groupoidal.rowKan h t)).2
  · intro g
    have hq := quasicategory_transposeHorizontalWeightedLimit_of_isSegalSpace c.1 Δ[0]
    let f := (horizontalWeightedLimitStdSimplex (transposeSimplicialSpace (obj X)) 0).inv
    let : InnerFibration f := (innerFibration_iff f).mpr (innerFibrations.of_isIso f)
    have hz := e.mpr ⟨quasicategory_of_innerFibration f,g⟩
    exact sectionOfTriv ((trivial_iso (Pasting.Finite.edgeIso X)).mpr (Groupoidal.edgeAmbient c hz))

theorem group :
    Valid h (groupoidal Free.X) ↔ IsCompleteSegalSpaceSpec (obj X) ∧ Group X := by
  rw [Valid,External.Real.group_iff baseForm]
  exact (and_congr_left' (css h)).trans (and_congr_right fun c => (all_arrows h).trans (edge_group h c))

include h in
theorem forward (d : Groupoidal.DiscreteTest (obj X)) : IsCompleteSegalSpaceSpec (obj X) ∧ Group X :=
  (group h).mp (External.Real.forward baseForm ((Rays.discrete h).mpr d))

include h in
theorem backward (q : IsCompleteSegalSpaceSpec (obj X) ∧ Group X) : Groupoidal.DiscreteTest (obj X) :=
  (Rays.discrete h).mp (External.Real.backward baseForm ((group h).mpr q))

include h in
theorem transfer :
    Groupoidal.DiscreteTest (obj X) ↔ IsCompleteSegalSpaceSpec (obj X) ∧ Group X :=
  ⟨forward h,backward h⟩

theorem discrete_iff :
    Nonempty (interpretation h (discreteForm baseForm)).Value ↔ Groupoidal.DiscreteTest (obj X) :=
  (valid_iff h _).symm.trans (Rays.discrete h)

theorem group_iff :
    Nonempty (interpretation h (Fillers.groupForm baseForm)).Value ↔
      IsCompleteSegalSpaceSpec (obj X) ∧ Group X :=
  (valid_iff h _).symm.trans (group h)

end
end RSTT.Simplicial.Split.Classified
