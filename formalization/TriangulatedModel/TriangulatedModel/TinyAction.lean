import TriangulatedModel.OpenCounit
import TriangulatedModel.DisplayActionChange

/-!
# The flat comparison is the image of the ordinary action

Use the same extension as in the general map-on-boxes rule.
Prove its equivalence, then present the split arrow at each name.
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


abbrev source := src 1 Generic.D.{u} Generic.A
abbrev target := tgt 1 Generic.D.{u} Generic.A

theorem source_code : Universe.HasCode source.{u}.hom :=
  src_code 1 Generic.D Generic.A (Generic.code Generic.second) (Generic.code Generic.first)

theorem target_code : Universe.HasCode target.{u}.hom :=
  tgt_code 1 Generic.D Generic.A (Generic.code Generic.second) (Generic.code Generic.first)

local instance source_fib : Fibration source.{u}.hom :=
  ((Universe.recognized _).mp source_code).2

local instance target_fib : Fibration target.{u}.hom :=
  ((Universe.recognized _).mp target_code).2

abbrev sourceFactor := factor source.{u} source_code
abbrev targetFactor := factor target.{u} target_code

abbrev before : source.{u} ⟶ target := ordinary 1 Generic.D Generic.A
abbrev after : sourceFactor.{u}.q ⟶ targetFactor.q :=
  FiberMap.action .flat before sourceFactor targetFactor

theorem after_beta :
    sourceFactor.{u}.i ≫ after =
      induced 1 Generic.D Generic.A ≫ targetFactor.i :=
  Over.OverMorphism.ext (FiberMap.action_beta .flat before sourceFactor targetFactor)

theorem after_weak : WeakEquivalence after.{u}.left :=
  weak 1 Generic.D Generic.A sourceFactor targetFactor after_beta

variable (a b : (universeType (shapeLock.obj Γ)).Value)
abbrev params := Generic.parameter a b
abbrev name := FiberMap.name .flat (params a b)
abbrev domain := FiberMap.family source (params a b)
abbrev codomain := FiberMap.family target (params a b)
abbrev sourceBox := FiberMap.family sourceFactor.q (name a b)
abbrev targetBox := FiberMap.family targetFactor.q (name a b)

def underlying : (arrow (domain a b) (codomain a b)).Value :=
  FiberMap.term before (params a b)

def action : (arrow (sourceBox a b) (targetBox a b)).Value :=
  Locked.Mapping.action .flat (domain a b) (codomain a b)
    sourceFactor targetFactor (underlying a b)

theorem action_eq : action a b = FiberMap.term after (name a b) :=
  FiberMap.image_eq .flat before sourceFactor targetFactor (params a b)

theorem action_body :
    ((sourceBox a b).body _ (action a b)).val =
      (sourceBox a b).coord ≫ after.left := by
  rw [action_eq]
  exact FiberMap.beta _ _

theorem action_beta (z : (domain a b).Value) :
    ((sourceBox a b).app _ (action a b) (Locked.introAt .flat (domain a b) sourceFactor z)).val =
      shapeDiscrete.homEquiv _ _ (z.val ≫ before.left) ≫ targetFactor.i.left := by
  refine Eq.trans (Locked.Mapping.action_beta .flat (domain a b) (codomain a b)
    sourceFactor targetFactor (underlying a b) z) ?_
  exact congrArg (fun t => shapeDiscrete.homEquiv _ _ t ≫ targetFactor.i.left)
    (FiberMap.apply before _ z)

theorem name_change (k : Δ ⟶ Γ) :
    name (Context.change a (shapeLock.map k)) (Context.change b (shapeLock.map k)) =
      k ≫ name a b := by
  unfold name params
  rw [Generic.parameter_pull]
  exact shapeDiscrete.homEquiv_naturality_left k _

theorem action_change (k : Δ ⟶ Γ) :
    (action (Context.change a (shapeLock.map k)) (Context.change b (shapeLock.map k))).val =
      k ≫ (action a b).val := by
  rw [action_eq,action_eq]
  change (FiberMap.term after (name _ _)).val = _
  have w : ∀ (x y : Δ ⟶ constant.obj Generic.pairs.{u}), x = y →
      (FiberMap.term after x).val = (FiberMap.term after y).val := by
    intro x y h;subst y;rfl
  exact (w _ _ (name_change a b k)).trans (FiberMap.change after (name a b) k)

end Context.A8
end RSTT.Triangulated
