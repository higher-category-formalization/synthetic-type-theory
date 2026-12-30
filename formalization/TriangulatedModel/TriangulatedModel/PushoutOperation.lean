import TriangulatedModel.SplitPushout

/-!
# The pushout operation on the generic span

Package the five span parameters as a pair of universal arrows
with equal source. The split operation abstracts over this context.
Evaluating it at a named span gives its selected gluing term and
the proof for the generic small motive.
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


namespace HomotopyPushout
open Universe Universe.Split
variable {B : Cubes.{u+1}} {A X Y Z : Over B}

open Branches Transport

namespace Primitive
open Context VariableGlue

theorem fst_fibration :
    Fibration (prod.fst : Universe.U.{u} ⨯ Universe.U.{u} ⟶ Universe.U.{u}) := by
  have := Universe.fibrant.{u}
  have t : IsPullback (prod.snd : Universe.U.{u} ⨯ Universe.U.{u} ⟶ Universe.U.{u}) prod.fst
      (terminal.from _) (terminal.from _) := by
    refine IsPullback.mk' (terminalIsTerminal.hom_ext _ _) ?_ ?_
    · exact fun _ _ _ e w => prod.hom_ext w e
    · exact fun _ a b _ => ⟨prod.lift b a,prod.lift_snd _ _,prod.lift_fst _ _⟩
  exact (fibration_iff _).mpr ((fibrations _).of_isPullback t (mem_fibrations _))

theorem source_fib : Fibration Maps.src.{u} := by
  have := Maps.ends_fibration.{u}
  have := fst_fibration.{u}
  exact inferInstanceAs (Fibration (Maps.ends.{u} ≫ prod.fst))

theorem base_fibrant : IsFibrant Spans.base.{u} := by
  have := Universe.fibrant.{u}
  have := source_fib.{u}
  have := isFibrant_of_fibration Maps.src.{u}
  have : Fibration Spans.firstCode.{u} := (fibration_iff _).mpr
    ((fibrations _).of_isPullback (IsPullback.of_hasPullback _ _).flip (mem_fibrations _))
  exact isFibrant_of_fibration Spans.firstCode

abbrev Q := Spans.pushout.{u}.replacement
abbrev G := SplitRule.glueType Spans.f.{u} Spans.g Q
abbrev P := SplitRule.body Spans.f.{u} Spans.g Q
abbrev fiber : Context.Family Spans.base.{u} := G.sigma P
abbrev value : fiber.{u}.Value := SplitRule.term Spans.f Spans.g Q

variable (Γ : Cubes.{u+1})

def spanType : Context.Family Γ := by
  have := base_fibrant.{u}
  exact ⟨⟨_,_,terminal.from Spans.base.{u},inferInstance⟩,terminal.from Γ⟩

def spanTerm (x : Γ ⟶ Spans.base.{u}) : (spanType Γ).Value :=
  ⟨x,terminalIsTerminal.hom_ext _ _⟩

abbrev motive := fiber.pull (spanType Γ).coord
abbrev signature := (spanType Γ).pi (motive Γ)

def operation : (signature Γ).Value :=
  (spanType Γ).lam (motive Γ) (substitute value (spanType Γ).coord)

theorem beta (x : Γ ⟶ Spans.base.{u}) :
    ((spanType Γ).app (motive Γ) (operation Γ) (spanTerm Γ x)).val =
      x ≫ value.val := by
  rw [operation,Context.Family.app_beta]
  change (spanType Γ).graph (spanTerm Γ x) ≫ (spanType Γ).coord ≫ value.val = _
  rw [← Category.assoc,Context.Family.graph_coord]
  rfl

def atSpan (x : Γ ⟶ Spans.base.{u}) :
    ((G.pull x).sigma (P.pull (G.lift x))).Value :=
  G.sumChange P value x

theorem application (x : Γ ⟶ Spans.base.{u}) :
    ((spanType Γ).app (motive Γ) (operation Γ) (spanTerm Γ x)).val =
      (atSpan Γ x).val := beta Γ x

theorem fst_value (x : Γ ⟶ Spans.base.{u}) :
    ((G.pull x).first (P.pull (G.lift x)) (atSpan Γ x)).val =
      x ≫ Spans.gluing.val := by
  rw [atSpan,Context.Family.first_pull]
  have t : (G.first P value).val = Spans.gluing.{u}.val :=
    (congrArg Subtype.val (SplitRule.first_beta _ _ _)).trans (as_gluing _ _ _)
  exact congrArg (x ≫ ·) t

theorem snd_value (x : Γ ⟶ Spans.base.{u}) :
    ((G.pull x).second (P.pull (G.lift x)) (atSpan Γ x)).val =
      x ≫ (SplitRule.lambda Spans.f Spans.g Q).val :=
  (G.second_pull P value x).trans (congrArg (x ≫ ·) (SplitRule.second_beta _ _ _))

private theorem lam_eq {Δ : Cubes.{u+1}} (D : Context.Family Δ)
    (T : Context.Display.{u+1}) (x y : D.total ⟶ T.V)
    (a : (Context.Family.mk T x).Value) (b : (Context.Family.mk T y).Value)
    (e : x = y) (h : a.val = b.val) :
    (D.lam (Context.Family.mk T x) a).val = (D.lam (Context.Family.mk T y) b).val := by
  subst y
  rw [show a = b from Subtype.ext h]

def lambdaAt {Δ : Cubes.{u+1}} (n : Δ ⟶ ⊤_ Cubes.{u+1}) :
    Δ ⟶ (signature Δ).d.E :=
  let D := Context.Family.mk (spanType Δ).d n
  (D.lam (fiber.pull D.coord) (substitute value D.coord)).val

theorem operation_change {Δ : Cubes.{u+1}} (k : Δ ⟶ Γ) :
    (operation Δ).val = k ≫ (operation Γ).val := by
  have h := (spanType Γ).lam_pull (motive Γ) (substitute value (spanType Γ).coord) k
  let D := (spanType Γ).pull k
  have e : (operation Δ).val = (D.lam (fiber.pull D.coord) (substitute value D.coord)).val :=
    congrArg (fun n => lambdaAt (Δ := Δ) n)
      (terminalIsTerminal.hom_ext (terminal.from Δ) (k ≫ terminal.from Γ))
  refine e.trans (Eq.trans ?_ (congrArg Subtype.val h))
  apply lam_eq D fiber.d (D.coord ≫ fiber.name)
    ((spanType Γ).lift k ≫ (spanType Γ).coord ≫ fiber.name)
    (substitute value D.coord)
    (substitute (substitute value (spanType Γ).coord) ((spanType Γ).lift k))
  · exact ((spanType Γ).lift_coord_assoc k _).symm
  · exact ((spanType Γ).lift_coord_assoc k _).symm

end Primitive
end HomotopyPushout
end RSTT.Triangulated
