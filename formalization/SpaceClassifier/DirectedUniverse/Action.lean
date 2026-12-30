import DirectedUniverse.Inclusion
import UniverseExtension.Morphisms
import ReedyModel.Equivalence

/-!
# The horizontal arrow-to-function comparison

Choose one section of the universal map of RS (A.29). Evaluate the lifted
arrow at the far endpoint. This gives a single morphism into the object of
functions between decoded types, hence a choice natural in all probes.
-/
open CategoryTheory HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Families.Covariant Transfer.Geometric
universe u v
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Action

abbrev arrows := Double.power intervalObject Spaces.{u}
abbrev initialData := Inputs pointed.{u}
abbrev start := atEnd Spaces.{u} 0
abbrev finish := atEnd Spaces.{u} 1
abbrev arrowsToInputs := a29 pointed.{u}

theorem trivial : Triv arrowsToInputs.{u} :=
  (a29_test pointed generic_left.1).mpr generic_left

theorem fib : Fib arrowsToInputs.{u} := by
  obtain ⟨M,c⟩ := compatible.{u+1}
  let _ := M
  exact (c.fib _).mp ((mem_trivialFibrations_iff _).mp ((c.triv _).mpr trivial)).1

abbrev P := Vertical.paths arrowsToInputs.{u}

/-- The same comparison that supplies a section also gives a vertical
homotopy rel input from its composite to the identity. -/
theorem contraction :
    ∃ (s : Hom initialData.{u} (Double.power intervalObject
        (Sec.context generic.{u} tests.inclusion)))
      (h : Hom (Double.power intervalObject (Sec.context generic.{u} tests.inclusion)) P.H),
      arrowsToInputs.comp s = .id _ ∧ P.source.comp h = s.comp arrowsToInputs ∧
      P.target.comp h = .id _ :=
  (criterion fib (Vertical.valid fib)).mp trivial

def chosen := Classical.choose contraction.{u}

theorem chosen_lies : arrowsToInputs.comp chosen.{u} = .id _ :=
  (Classical.choose_spec (Classical.choose_spec contraction)).1

theorem any_lift {X : Double.{v}}
    (h : Hom X (Double.power intervalObject (Sec.context generic.{u} tests.inclusion))) :
    ∃ k : Hom X P.H,
      P.source.comp k = chosen.comp (arrowsToInputs.comp h) ∧ P.target.comp k = h := by
  obtain ⟨k,_,a,b⟩ := Classical.choose_spec contraction.{u}
  exact ⟨k.comp h,congrArg (fun f => Hom.comp f h) a,congrArg (fun f => Hom.comp f h) b⟩

theorem over : (postAt intervalObject pointed).comp chosen.{u} = Sec.drop pointed start :=
  congrArg (Sec.drop pointed start).comp chosen_lies

theorem starts : (atEnd _ 0).comp chosen.{u} = (Sec.var pointed start).map :=
  congrArg (Sec.var pointed start).map.comp chosen_lies

def value : Sec pointed.{u} (finish.comp (Sec.drop pointed start)) :=
  ⟨(atEnd _ 1).comp chosen,congrArg finish.comp over⟩

abbrev A := embed.comp start.{u}
abbrev B := embed.comp finish.{u}

/-- Decode a term of the source via the classification, transport, and
encode the resulting term of the target via the same classification. -/
def action : Maps.FunctionOn A.{u} B :=
  (inclusionSquare.encode value).pull (Codes.Change.unpack inclusionSquare start)

def arrToFun : Hom arrows.{u} Maps.Object := Maps.pack action

theorem at_start : Maps.source.comp arrToFun.{u} = A := rfl
theorem at_finish : Maps.target.comp arrToFun.{u} = B := rfl

theorem apply_at {X : Double.{v}} (a : Hom X arrows.{u}) :
    Maps.read (arrToFun.comp a) = action.pull (lift Codes.d A a) :=
  (Maps.read_pull _ a).trans (congrArg (fun t => Sec.pull t (lift Codes.d A a))
    (Maps.read_pack action))

theorem evaluate :
    (Maps.read arrToFun.{u}).map.comp (Codes.Change.pack inclusionSquare start) =
      (inclusionSquare.encode value).map := by
  unfold arrToFun
  rw [Maps.read_pack]
  exact congrArg (inclusionSquare.encode value).map.comp
    (Codes.Change.unpack_pack inclusionSquare start)

abbrev endpoints := pair start.{u} finish
abbrev codes := tensor embed.{u} embed
abbrev functions := Sec.context Maps.endpoints codes.{u}

/-- The target ranges over pairs of space codes. Its fibers contain
all maps between the corresponding decoded types. -/
def comparison : Hom arrows.{u} functions :=
  Sec.extend endpoints ⟨arrToFun,rfl⟩

theorem endpoints_eq :
    (Sec.drop Maps.endpoints codes).comp comparison.{u} = endpoints := rfl

theorem read_eq :
    (Sec.var Maps.endpoints codes).map.comp comparison.{u} = arrToFun := rfl

def directedUnivalence : Prop := Levelwise comparison.{u}

end Action
end
end RSTT.Simplicial.DirectedUniverse
