import TriangulatedModel.UnaryLocality
import TriangulatedModel.PhoaChange

/-!
# Locality at the two unary inequalities

The constraint is a pair of interval identities. Its display
is monic, and the Phoa bounds give a section. This argument
works with a varying target of any size over any parameter.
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

open A2 A2.Phoa
variable {X : Cubes.{u}} (f : (fn X).Value) (i : X ⟶ interval) (D : Family X)

abbrev constraints : Over X := Over.mk (both f i).projection
abbrev display : Over X := Over.mk D.projection

instance : IsIso (constraints f i).hom := by
  have : Mono (both f i).d.p := pair_mono
  have : Mono (both f i).projection := (both f i).square.mono_snd_of_mono
  let s := (both f i).graph (boundAt f i)
  have e : s ≫ (both f i).projection = 𝟙 X := Family.graph_projection _ _
  refine ⟨s,?_,e⟩
  apply (cancel_mono (both f i).projection).mp
  change ((both f i).projection ≫ s) ≫ _ = _
  rw [Category.assoc,e,Category.comp_id,Category.id_comp]

instance : Fibration (display D).hom := inferInstanceAs (Fibration D.projection)

abbrev localType := law (constraints f i) (display D)

theorem local_trivial :
    trivialFibrations _ (localType f i D).projection :=
  valid (constraints f i) (display D)

variable [IsFibrant X]

theorem local_tests : World.Closed.covers (localType f i D) := by
  have := (localType f i D).total_fibrant
  exact (World.Closed.iterated_iff _).mp
    ((mem_trivialFibrations_iff _).mp (local_trivial f i D)).2

def witness : (localType f i D).Value :=
  (World.Closed.inhabit (localType f i D) (local_tests f i D)).some

theorem extend {Y : Cubes.{u}} (k : Y ⟶ X) [Mono k]
    (v : ((localType f i D).pull k).Value) :
    ∃ w : (localType f i D).Value, substitute w k = v :=
  World.Closed.extend _ (local_tests f i D) k v

end Unary
end StrictFlat
end Context
end RSTT.Triangulated
