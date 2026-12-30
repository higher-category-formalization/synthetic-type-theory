import CategoryUniverse.Transfer
import CubicalReflection.Embedded

/-! Use the dependent arrow test to select the subobject in every
input family, before choosing a name in the category universe. -/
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
open TinyInterval.Derived HomotopicalAlgebra
namespace Selection
variable {B X E : SSet.{u}} (p : E ⟶ B) [SSet.InnerFibration p] (f : X ⟶ B)

abbrev admitted :=
  ∃ c : Locus.present.obj X ⟶ Locus.present.obj (Locus.names p),
    c ≫ Locus.display p = Locus.present.map f

theorem criterion : admitted p f ↔ trivialFibrations _ (Arrows.cubical p f) :=
  (Locus.embedded p f).trans (Arrows.cubical_iff p f)

theorem witnesses : admitted p f ↔ Nonempty (HornLifts.Coherent (pullback.snd p f)) :=
  (Locus.pull p f).trans HornLifts.coherent_iff.symm

omit [SSet.InnerFibration p] in
theorem only_one (h : admitted p f) :
    ∃! c : Locus.present.obj X ⟶ Locus.present.obj (Locus.names p),
      c ≫ Locus.display p = Locus.present.map f := by
  obtain ⟨c,e⟩ := h
  exact ⟨c,e,fun _ e' => (cancel_mono (Locus.display p)).mp (e'.trans e.symm)⟩

abbrev codesFor {Y : SSet.{u}} (q : Y ⟶ X) (d : Hom (Diagrams.indexed X) codes.{u}) :=
  ClassifiesCocartesianFibration q (Diagrams.index X d)

def name {Y : SSet.{u}} (q : Y ⟶ X) (h : IsCocartesianFibration q) :
    Hom (Diagrams.indexed X) codes.{u} :=
  (Elements.names _).symm (Straightening.straighten q h)

theorem represents {Y : SSet.{u}} (q : Y ⟶ X) (h : IsCocartesianFibration q) :
    codesFor q (name q h) := by
  rw [codesFor,Diagrams.index,name,Equiv.apply_symm_apply]
  exact Straightening.classifies q h

theorem classifies : trivialFibrations _ (Arrows.cubical p f) ↔
    ∃ d : Hom (Diagrams.indexed X) codes.{u}, codesFor (pullback.snd p f) d := by
  rw [← criterion,admitted,Locus.pull]
  exact ⟨fun h => ⟨name _ h,represents _ h⟩,fun ⟨_,h⟩ => h.1⟩

/-- The generic name over the selected locus, before any further
change of base. -/
def generic := name _ (Locus.generic p)

theorem natural (g : X ⟶ Locus.names p) (e : g ≫ Locus.incl p = f) :
    ClassifiesCocartesianFibration (pullback.snd p f)
      (Straightening.lift.map g ≫ Diagrams.index _ (generic p)) := by
  subst f
  exact (represents _ (Locus.generic p)).of_isPullback
    (IsPullback.of_right' (.of_hasPullback _ _) (.of_hasPullback _ _))

theorem unique (g : X ⟶ Locus.names p) (e : g ≫ Locus.incl p = f)
    (d : Hom (Diagrams.indexed X) codes.{u}) :
    codesFor (pullback.snd p f) d ↔
      AreHomotopic (Straightening.lift.map g ≫ Diagrams.index _ (generic p))
        (Diagrams.index X d) :=
  ⟨(natural p f g e).areHomotopic,(natural p f g e).of_areHomotopic⟩

theorem compares {Y : SSet.{u}} (q : Y ⟶ X) {d : Hom (Diagrams.indexed X) codes.{u}}
    (h : codesFor q d) :
    ∃ g : MapOver (Straightening.lift.map q) (Diagrams.projection X d),
      SimplicialMap.IsCategoricalEquivalence g.hom := by
  let c := ((Straightening.small_iff h.1 _).mpr h).some
  let b := (Diagrams.internal_classification X d).some
  exact ⟨between c b,between_equivalence c b⟩

end Selection
end
end RSTT.CategoryUniverse
