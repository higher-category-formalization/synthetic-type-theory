import TriangulatedModel.TinyAction

/-!
# The equivalence witness for the actual comparison

The interpretation of the tiny-interval axiom quantifies over the
target of the modal action and contracts its homotopy fibers. It
is chosen over the parameter of a pair of flat names.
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


theorem section_exists :
    ∃ w : constant.obj Generic.pairs.{u} ⟶ Fibers.isEquiv after,
      w ≫ Fibers.proof after = 𝟙 _ := by
  have := after_weak.{u}
  exact (Fibers.detects after (𝟙 _)).mpr (Fibers.total _ _)

variable (a b : (universeType (shapeLock.obj Γ)).Value)

def equivalence : Family Γ :=
  ⟨⟨_,_,Fibers.proof after,Fibers.proof_fibration _⟩, name a b⟩

theorem small_equivalence : (equivalence a b).d.Bounded :=
  Universe.small_isEquiv (factor_bound _ source_code) (factor_bound _ target_code) after

def witness : (equivalence a b).Value :=
  ⟨name a b ≫ section_exists.choose,by
    change (_ ≫ _) ≫ Fibers.proof after = name a b
    rw [Category.assoc,section_exists.choose_spec]
    exact Category.comp_id (name a b)⟩

theorem witness_change (k : Δ ⟶ Γ) :
    (witness (Context.change a (shapeLock.map k)) (Context.change b (shapeLock.map k))).val =
      k ≫ (witness a b).val := by
  change name _ _ ≫ section_exists.choose = k ≫ name a b ≫ section_exists.choose
  rw [name_change,Category.assoc]

abbrev inducedAction := (act after).app (Over.mk (name a b))

theorem induced_projection :
    (inducedAction a b).left ≫ (targetBox a b).projection = (sourceBox a b).projection :=
  act_first after _

theorem induced_body :
    (inducedAction a b).left ≫ (targetBox a b).coord =
      ((sourceBox a b).body _ (action a b)).val := by
  rw [action_body]
  exact act_second after _

theorem equivalent : WeakEquivalence (inducedAction a b).left :=
  (Fibers.detects after _).mp ⟨(witness a b).val,(witness a b).2⟩

theorem contractible : trivialFibrations _ (equivalence a b).projection :=
  Fibers.unique after _ (equivalent a b)

end Context.A8
end RSTT.Triangulated
