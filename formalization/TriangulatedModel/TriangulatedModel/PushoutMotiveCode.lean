import TriangulatedModel.PushoutGluing

/-! # Coding the motive variable as a split function to the universe -/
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


namespace HomotopyPushout
open Universe Universe.Split
variable {B : Cubes.{u+1}} {A X Y Z : Over B}

open Branches Transport

namespace Primitive.Motives
open Context

open Constructors

abbrev codomain := (universeType Spans.base.{u}).pull target.projection
abbrev functions := target.{u}.pi codomain
abbrev source := Q.{u}.q
abbrev toTarget : source.{u}.left ⟶ target.total := Spans.decoded.{u}.flip.isoPullback.hom

theorem over : toTarget.{u} ≫ target.projection = source.hom :=
  Spans.decoded.{u}.flip.isoPullback_hom_fst

abbrev input := toTarget.{u} ≫ target.input codomain

theorem input_square :
    IsPullback input.{u} source.hom (Display.input target.d codomain.d)
      (target.encode codomain) := by
  have : IsIso toTarget.{u} := inferInstanceAs (IsIso Spans.decoded.{u}.flip.isoPullback.hom)
  have s : IsPullback toTarget.{u} source.hom target.projection (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨over.trans (Category.comp_id _).symm⟩
  have h := s.paste_horiz (target.input_square codomain)
  rw [Category.id_comp] at h
  exact h

abbrev put := CartesianMonoidalCategory.fst source.{u}.left U.{u}
abbrev code := CartesianMonoidalCategory.snd source.{u}.left U.{u}

open MonoidalCategory in
def output : source.{u}.left ⊗ U.{u} ⟶ pullback (Display.read target.{u}.d codomain.d) codomain.d.p :=
  pullback.lift (put.{u} ≫ input) code (terminalIsTerminal.hom_ext _ _)

theorem output_square :
    IsPullback output.{u} put (Display.output target.d codomain.d) input := by
  refine IsPullback.of_right ?_ (show output.{u} ≫ Display.output target.d codomain.d =
    put ≫ input from pullback.lift_fst _ _ _) (IsPullback.of_hasPullback _ _).flip
  change IsPullback (output.{u} ≫ Display.result target.d codomain.d) _ _ _
  rw [show output.{u} ≫ Display.result target.d codomain.d = code from pullback.lift_snd _ _ _]
  refine IsPullback.mk' (terminalIsTerminal.hom_ext _ _) ?_ ?_
  · exact fun _ _ _ h k => CartesianMonoidalCategory.hom_ext _ _ k h
  · exact fun _ x y _ => ⟨CartesianMonoidalCategory.lift y x,
      CartesianMonoidalCategory.lift_snd _ _,CartesianMonoidalCategory.lift_fst _ _⟩

abbrev tag := Products.comparison input_square.{u} output_square

theorem square :
    IsPullback tag.{u} (Motive.names source).hom functions.d.p functions.name :=
  Products.comparison_square _ _

theorem evaluate :
    Products.compareArg input_square.{u} output_square ≫ target.evaluate codomain ≫
      Display.result target.d codomain.d = Motive.universal source := by
  have h : Products.compareArg input_square.{u} output_square ≫ target.evaluate codomain =
      Products.ev source.hom put ≫ output := Products.compareArg_ev _ _
  rw [← Category.assoc,h,Category.assoc]
  rw [show output.{u} ≫ Display.result target.d codomain.d = code from pullback.lift_snd _ _ _]
  rfl

end Primitive.Motives
end HomotopyPushout
end RSTT.Triangulated
