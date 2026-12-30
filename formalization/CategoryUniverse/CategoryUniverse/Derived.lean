import CategoryUniverse.Selection
import CubicalReflection.Selection
import CubicalReflection.Exact

/-! The tiny test on an arbitrary family, and homotopical reflection
of the representing object together with its dependent projection. -/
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
namespace Reflection
variable {E B X : SSet.{u}} (p : E ⟶ B) [SSet.InnerFibration p]
open TinyInterval.Derived.Selection (project base)

theorem tiny (f : X ⟶ B) :
    trivialFibrations _ (pullback.snd (project p) (base f)) ↔
      ∃ d : Hom (Diagrams.indexed X) codes.{u}, Selection.codesFor (pullback.snd p f) d :=
  (TinyInterval.Derived.Selection.criterion p f).symm.trans
    ((Arrows.cubical_iff p f).trans (Selection.classifies p f))

theorem arbitrary {T : Cubes.{u}} (b : T ⟶ Locus.present.obj B) :
    (∃ c : T ⟶ Locus.present.obj (Locus.names p), c ≫ Locus.display p = b) ↔
      ∃ d : Hom (Diagrams.indexed _) codes.{u},
        Selection.codesFor (pullback.snd p (Locus.decode b)) d :=
  (TinyInterval.Derived.Selection.arbitrary p b).trans (tiny p _)

/-- The same computation with a fixed boundary of lifts already supplied. -/
theorem relative (f : X ⟶ B) {d : Hom (Diagrams.indexed X) codes.{u}}
    (h : Selection.codesFor (pullback.snd p f) d)
    {V W : Cubes.{u}} (i : V ⟶ W) [Mono i] (b : W ⟶ Locus.present.obj X.op)
    (a : V ⟶ Tiny.Witness 1 (TinyInterval.Derived.Selection.display p))
    (e : a ≫ project p = i ≫ b ≫ base f) :
    ∃ t, i ≫ t = a ∧ t ≫ project p = b ≫ base f :=
  TinyInterval.Derived.Selection.relative p f
    ((TinyInterval.Derived.Selection.iff_cocartesian p f).mpr h.1) i b a e

def reedy : TinyInterval.Derived.restrict.obj TinyInterval.Derived.Families.classifier.{u}.obj ≅
    Reedy.obj codes.{u} :=
  TinyInterval.Derived.Families.comparison ≪≫ (Reedy.present _).symm

def name {T : Double.{u+1}} (f : Hom T codes.{u}) :=
  Reedy.map f ≫ reedy.inv

theorem classified {T : Double.{u+1}} (f : Hom T codes.{u}) :
    IsPullback (Reedy.map (Elements.value f)) (Reedy.map (Elements.projection f))
      (Reedy.map Elements.project ≫ reedy.inv) (name f) := by
  have h : IsPullback (𝟙 _) (Reedy.map Elements.project.{u})
      (Reedy.map Elements.project ≫ reedy.inv) reedy.inv := by
    apply IsPullback.of_horiz_isIso
    constructor
    rw [Category.id_comp]
  exact (Reedy.context Elements.project f).paste_horiz h

variable {T : Cubes.{u+1}} (R : Resolution T)
theorem extend :
    HasLiftingProperty (TinyInterval.Derived.restrict.map R.unit)
      (Reedy.map Elements.project.{u}) :=
  R.lift Elements.relative.reedy


/-- The universal projection itself admits every relative extension
across the unit of homotopical reflection. -/
theorem extend_family :
    HasLiftingProperty R.unit (embed.map (Reedy.map Elements.project.{u})) :=
  (inclusion.hasLiftingProperty_iff _ _).mp (extend R)

theorem extend_codes (a : T ⟶ embed.obj (Reedy.obj codes.{u})) :
    ∃ b : R.target ⟶ embed.obj (Reedy.obj codes.{u}), R.unit ≫ b = a := by
  let v := Reedy.map (terminalMap codes.{u})
  have : HasLiftingProperty R.unit (embed.map v) :=
    (inclusion.hasLiftingProperty_iff _ _).mp (R.lift (Categories.terminalFib _))
  have t : IsTerminal (embed.obj (Reedy.obj unitObject.{u+1})) :=
    terminalObj.isTerminalObj embed _
  let s : CommSq a R.unit (embed.map v) (t.from R.target) := ⟨t.hom_ext _ _⟩
  exact ⟨s.lift,s.fac_left⟩

theorem extend_terms (a : T ⟶ embed.obj (Reedy.obj Elements.total.{u}))
    (b : R.target ⟶ embed.obj (Reedy.obj codes.{u}))
    (e : a ≫ embed.map (Reedy.map Elements.project) = R.unit ≫ b) :
    ∃ t, R.unit ≫ t = a ∧ t ≫ embed.map (Reedy.map Elements.project) = b := by
  have := extend_family R
  let s : CommSq a R.unit (embed.map (Reedy.map Elements.project)) b := ⟨e⟩
  exact ⟨s.lift,s.fac_left,s.fac_right⟩

end Reflection
end
end RSTT.CategoryUniverse
