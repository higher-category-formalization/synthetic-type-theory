import TriangulatedModel.UnaryUniversal
import TriangulatedModel.UnaryAt

/-!
# Decoding the evidence at an input

The actual A6 section gives a witness for the sliced map.
At every new parameter we compute its value on any target
element and any proof of the two bounds.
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


abbrev W := condition variableAt.{u}
abbrev D := modelAt variableAt.{u}

variable {X : Cubes.{u+1}} (z : (site X).Value)

abbrev image := ((act (constant W D)).app (Over.mk (select z))).left

theorem decoded :
    Nonempty (decode (result z)).Value ↔ WeakEquivalence (image z) := by
  let A := predicate variableAt.{u}
  let h := predicate_small variableAt.{u}
  have e : result z = (uncoded z).classify h := (A.classify_pull h (select z)).symm
  rw [e]
  refine ((uncoded z).quoteEquiv h).symm.nonempty_congr.trans ?_
  refine Iff.trans ?_ (Fibers.detects (constant W D) (select z))
  exact ⟨fun ⟨t⟩ => ⟨t.val,t.2.trans (Category.comp_id _)⟩,
    fun ⟨t,w⟩ => ⟨⟨t,w.trans (Category.comp_id _).symm⟩⟩⟩

theorem mapped : WeakEquivalence (image z) := (decoded z).mp ⟨atInput z⟩

def insertedValue (d : (D.pull (select z)).Value) : X ⟶ pullback (select z) D.projection :=
  pullback.lift (𝟙 X) (D.pair (select z) d)
    ((Category.id_comp _).trans (D.pair_projection _ _).symm)

theorem computes (d : (D.pull (select z)).Value) :
    insertedValue z d ≫ image z ≫
      Universe.Split.second (Over.mk (select z)) (maps (shownAs W) (shownAs D)) ≫
      (exponential W D).coord = (constantAt W D (select z) d).val := by
  have h : image z ≫
      Universe.Split.second (Over.mk (select z)) (maps (shownAs W) (shownAs D)) =
      pullback.snd (select z) D.projection ≫ (constant W D).left := act_second _ _
  rw [← Category.assoc (image z),h,Category.assoc (pullback.snd _ _),
    ← Category.assoc (insertedValue z d),insertedValue,pullback.lift_snd]
  rfl

def asImage (d : (D.pull (select z)).Value) :
    ((W.pull (select z)).pi (output W D (select z))).Value :=
  ⟨insertedValue z d ≫ image z ≫
    Universe.Split.second (Over.mk (select z)) (maps (shownAs W) (shownAs D)) ≫
    (exponential W D).coord,by rw [computes]; exact (constantAt W D (select z) d).2⟩

theorem realizes (d : (D.pull (select z)).Value) :
    asImage z d = (W.pull (select z)).lam _ (inserted W D (select z) d) :=
  (Subtype.ext (computes z d)).trans (lambda_at W D (select z) d)

theorem evaluation_at (d : (D.pull (select z)).Value) (w : (W.pull (select z)).Value) :
    WeakEquivalence (image z) ∧
    ((W.pull (select z)).app _ (asImage z d) w).val = d.val := by
  refine ⟨mapped z,?_⟩
  rw [realizes,Family.app_beta]
  exact Family.graph_projection_assoc _ _ _

open A2 A2.Phoa
variable (f : (fn X).Value) (i : X ⟶ interval) (a : (SimplicialUniverse.type X).Value)

theorem target_input :
    SimplicialUniverse.decodeTerm a = D.pull (select (input f i a)) := by
  have h := model_select (input f i a)
  unfold modelAt at h
  rw [code_input] at h
  exact h

theorem constraint_input :
    both f i = W.pull (select (input f i a)) := by
  have h := condition_select (input f i a)
  unfold condition at h
  rw [map_input,index_input] at h
  exact h

def target (d : (SimplicialUniverse.decodeTerm a).Value) :
    (D.pull (select (input f i a))).Value :=
  ⟨d.val,d.2.trans (eq_of_heq (Family.mk.inj (target_input f i a)).2)⟩

def proofArg (w : (both f i).Value) :
    (W.pull (select (input f i a))).Value :=
  ⟨w.val,w.2.trans (eq_of_heq (Family.mk.inj (constraint_input f i a)).2)⟩

theorem specialize (d : (SimplicialUniverse.decodeTerm a).Value) (w : (both f i).Value) :
    let z := input f i a
    WeakEquivalence (image z) ∧
      ((W.pull (select z)).app _ (asImage z (target f i a d)) (proofArg f i a w)).val = d.val :=
  evaluation_at (input f i a) (target f i a d) (proofArg f i a w)

end Unary
end StrictFlat
end Context
end RSTT.Triangulated
