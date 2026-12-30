import TriangulatedModel.PresentedArrow
import TriangulatedModel.CrispGeneric
import TriangulatedModel.FlatOut
import TriangulatedModel.LatticeTerms

/-!
# The representing type and its split counit

Work over the point-evaluation of the universe. Present the interval
power by the slice exponential and transpose its counit to a term.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory




namespace Context.A8
open Crisp Universe.Split
variable {Γ Δ : Cubes.{u+1}}

abbrev pow {Γ : Cubes.{u}} (A : Family Γ) := arrow (A2.I Γ) A

def intervalAt (K : SSet.{u}) : Presents (A2.I (constant.obj K)) (Crisp.axis K) := by
  refine ⟨CartesianMonoidalCategory.snd _ _, IsPullback.mk' (terminalIsTerminal.hom_ext _ _) ?_ ?_⟩
  · exact fun _ x y h k => CartesianMonoidalCategory.hom_ext x y k h
  · exact fun _ x y _ => ⟨CartesianMonoidalCategory.lift y x,
      CartesianMonoidalCategory.lift_snd _ _,CartesianMonoidalCategory.lift_fst _ _⟩

abbrev base := constant.obj Generic.names.{u}
abbrev input := Generic.input.{u}
abbrev rep := (R 1).obj input.{u}
abbrev display := Crisp.display _ (R_code 1 input.{u} Generic.input_code)
abbrev small : display.{u}.Bounded := bounded _ (R_code 1 input.{u} Generic.input_code)
abbrev representative : Family base.{u} := ⟨display,𝟙 _⟩
abbrev received := decode (code Generic.principal.{u})

def presentsRep : Presents representative.{u} rep :=
  ⟨𝟙 _,IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩⟩

def presentsInput : Presents received.{u} input :=
  ⟨pullback.snd _ _,(IsPullback.of_hasPullback _ _).flip⟩

abbrev presentsPower : Presents (pow representative.{u}) (maps (Crisp.axis _) rep) :=
  (intervalAt _).function presentsRep

def counit : (arrow (pow representative.{u}) received).Value :=
  presentsPower.term presentsInput (Crisp.evaluate input)

theorem counit_beta :
    presentsPower.{u}.toTotal.hom ≫ ((pow representative).body _ counit).val =
      (Crisp.evaluate input).left ≫ presentsInput.coord :=
  Presents.term_beta _ _ _

theorem realizes :
    presentsPower.{u}.toTotal.hom ≫ ((pow representative).body _ counit).val =
      (Crisp.axiom8_adjunction.counit.app input).left ≫ presentsInput.coord := by
  rw [Crisp.counit,counit_beta]

theorem power_change (A : Family Γ) (k : Δ ⟶ Γ) :
    (pow (A.pull k)).name = k ≫ (pow A).name :=
  Arrow.change (A2.I Γ) A k _ _ (terminalIsTerminal.hom_ext _ _) rfl

end Context.A8
end RSTT.Triangulated
