import TriangulatedModel.UnaryInput
import TriangulatedModel.CodeTransport

/-!
# A single universal argument for the small unary law

Classify once over the terminal context. Every input determines
a map to its total site. The selected section reindexes along
these maps, so its application is strictly natural, also over
parameters that are not fibrant.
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


namespace Context
open ModeAction
namespace StrictFlat

namespace Unary
open Universe.Split


abbrev point := ⊤_ Cubes.{u+1}
abbrev parameters := (site point.{u}).total
abbrev variableAt := generic point.{u}

variable {X Y : Cubes.{u+1}} (z : (site X).Value) (p : Y ⟶ X)

def select : X ⟶ parameters :=
  (site point).pair (terminal.from X) ⟨z.val,by
    exact z.2.trans (eq_of_heq (Family.mk.inj (site_pull (terminal.from X))).2)⟩

theorem coord_select :
    select z ≫ (site point).coord = z.val := Family.pair_coord _ _ _

theorem select_along : select (along z p) = p ≫ select z := by
  apply (site point).square.hom_ext
  · rw [coord_select,Category.assoc,coord_select]
    rfl
  · exact terminalIsTerminal.hom_ext _ _

theorem variable_select : along variableAt (select z) = z :=
  Subtype.ext (coord_select z)

theorem condition_select : condition z = (condition variableAt).pull (select z) := by
  simpa only [variable_select] using condition_along variableAt (select z)

theorem model_select : modelAt z = (modelAt variableAt).pull (select z) := by
  simpa only [variable_select] using model_along variableAt (select z)

def result : (universeType X).Value :=
  Context.change (lawName point) (select z)

theorem result_along : result (along z p) = Context.change (result z) p :=
  Subtype.ext (by
    change select (along z p) ≫ (lawName point).val = p ≫ select z ≫ (lawName point).val
    rw [select_along,Category.assoc])

local instance : IsFibrant point.{u} :=
  (isFibrant_iff_of_isTerminal (𝟙 point.{u}) terminalIsTerminal).mpr inferInstance

def atInput : (decode (result z)).Value :=
  substitute ((site point).body _ (uniform point)) (select z)

theorem apply_beta :
    (atInput z).val = select z ≫ (sectionTerm point).val := by
  unfold atInput uniform
  rw [Family.beta]
  rfl

theorem apply_along :
    (atInput (along z p)).val = p ≫ (atInput z).val := by
  rw [apply_beta,apply_beta,select_along,Category.assoc]

abbrev uncoded := (predicate variableAt).pull (select z)

def universalProof : (predicate variableAt.{u}).Value :=
  (predicate variableAt).unquoteTerm (predicate_small variableAt) (sectionTerm point)

def evidence : (uncoded z).Value :=
  substitute universalProof (select z)

theorem evidence_along :
    (evidence (along z p)).val = p ≫ (evidence z).val := by
  change select (along z p) ≫ universalProof.val = p ≫ select z ≫ universalProof.val
  rw [select_along,Category.assoc]

theorem quote_evidence :
    ((uncoded z).quoteTerm (predicate_small variableAt) (evidence z)).val =
      (atInput z).val := by
  rw [apply_beta]
  refine ((predicate variableAt).quoteTerm_pull (predicate_small variableAt)
    universalProof (select z)).trans ?_
  exact congrArg (fun t => select z ≫ t.val)
    ((predicate variableAt).quote_unquote (predicate_small variableAt) (sectionTerm point))

end Unary
end StrictFlat
end Context
end RSTT.Triangulated
