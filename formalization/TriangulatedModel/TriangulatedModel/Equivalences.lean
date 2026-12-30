import TriangulatedModel.Diagonal
import TriangulatedModel.Fibrant
import TriangulatedModel.MapEvaluation

/-!
# The display of equivalences of small cubical families

An equivalence is a map of families equipped with a center and paths
from the center in each homotopy fiber. We use the actual identity
map of the generic family at the diagonal.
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

namespace Universe.Equivalences

abbrev object := Fibers.isEquiv Maps.opMap.{u}
abbrev witness : object.{u} ⟶ Maps.base := Fibers.proof Maps.opMap
abbrev display : object.{u} ⟶ Maps.pair := witness ≫ Maps.ends
abbrev target : object.{u} ⟶ U := display ≫ Maps.right

local instance src_fib : Fibration (Over.mk Maps.srcDisplay.{u}).hom := Maps.first_fib _
local instance tgt_fib : Fibration (Over.mk Maps.tgtDisplay.{u}).hom := Maps.first_fib _

theorem witness_fibration : Fibration witness.{u} := Fibers.proof_fibration Maps.opMap

theorem display_fibration : Fibration display.{u} := by
  have := witness_fibration.{u}
  have := Maps.ends_fibration.{u}
  unfold display
  infer_instance

theorem classified {X : Cubes.{u+1}} (x : X ⟶ Maps.base.{u}) :
    (∃ a : X ⟶ object, a ≫ witness = x) ↔ WeakEquivalence (Maps.atCode x) :=
  Fibers.detects Maps.opMap x

theorem extend_witness {X A : Cubes.{u+1}} {i : A ⟶ X} [Mono i]
    {a : A ⟶ object.{u}} {x : X ⟶ Maps.base} (e : a ≫ witness = i ≫ x)
    (h : WeakEquivalence (Maps.atCode x)) :
    ∃ b : X ⟶ object, i ≫ b = a ∧ b ≫ witness = x := by
  have sq : CommSq a i witness x := ⟨e⟩
  have := Fibers.relative Maps.opMap sq h
  exact ⟨sq.lift,sq.fac_left,sq.fac_right⟩

def identity : U.{u} ⟶ object.{u} := ((classified Maps.name).mpr Maps.name_weak).choose

theorem identity_map : identity.{u} ≫ witness = Maps.name :=
  ((classified Maps.name).mpr Maps.name_weak).choose_spec

theorem identity_over : identity.{u} ≫ display = prod.lift (𝟙 _) (𝟙 _) := by
  rw [display, ← Category.assoc, identity_map, Maps.name_ends]


abbrev idToEquiv : Over.mk (Diagonal.endpoints U.{u}) ⟶ Over.mk display :=
  @Diagonal.J _ _ display identity Universe.fibrant display_fibration identity_over

theorem beta : Diagonal.refl U.{u} ≫ idToEquiv.left = identity :=
  @Diagonal.beta _ _ display identity Universe.fibrant display_fibration identity_over

theorem refl_map : Diagonal.refl U.{u} ≫ idToEquiv.left ≫ witness = Maps.name := by
  rw [← Category.assoc, beta, identity_map]

end Universe.Equivalences
end RSTT.Triangulated
