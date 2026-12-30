import TriangulatedModel.TinyLocks

/-!
# Comparing the open split arrow to the paired display

Explicit isomorphisms give the two comprehensions in the locked
context. They send evaluation of the ordinary action to its
presentation by the paired split function.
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


attribute [local instance] source_fib target_fib

variable (a b : (universeType (shapeLock.obj Γ)).Value)

abbrev leftFamily := arrow (decode b) (repr (again a))
abbrev rightFamily := arrow (pow (decode b)) (decode a)

def domainPresentation : Presents (leftFamily a b) (Over.mk (domain a b).projection) := by
  refine ⟨(domain a b).coord ≫ presentSource.coord,?_⟩
  have w := ((domain a b).square.paste_horiz presentSource.square)
  change IsPullback _ (domain a b).projection (arrow second firstRep).d.p
    (leftFamily a b).name
  have t := congrArg (IsPullback ((domain a b).coord ≫ presentSource.coord)
    (domain a b).projection (arrow second firstRep).d.p) (weakened_source a b)
  exact t.mpr w

def codomainPresentation : Presents (rightFamily a b) (Over.mk (codomain a b).projection) := by
  refine ⟨(codomain a b).coord ≫ presentTarget.coord,?_⟩
  have w := ((codomain a b).square.paste_horiz presentTarget.square)
  change IsPullback _ (codomain a b).projection (arrow (pow second) first).d.p
    (rightFamily a b).name
  have t := congrArg (IsPullback ((codomain a b).coord ≫ presentTarget.coord)
    (codomain a b).projection (arrow (pow second) first).d.p) (weakened_target a b)
  exact t.mpr w

def ordinaryAt : Over.mk (domain a b).projection ⟶ Over.mk (codomain a b).projection :=
  Over.homMk ((act before).app (Over.mk (params a b))).left (act_first before _)

def splitAction : (arrow (leftFamily a b) (rightFamily a b)).Value :=
  (domainPresentation a b).term (codomainPresentation a b) (ordinaryAt a b)

theorem underlying_beta :
    ((domain a b).body _ (underlying a b)).val = (ordinaryAt a b).left ≫ (codomain a b).coord :=
  (FiberMap.beta before _).trans (act_second before (Over.mk (params a b))).symm

theorem split_beta :
    (domainPresentation a b).toTotal.hom ≫ ((leftFamily a b).body _ (splitAction a b)).val =
      ((domain a b).body _ (underlying a b)).val ≫ presentTarget.coord := by
  rw [underlying_beta,Category.assoc]
  exact Presents.term_beta _ _ _

theorem underlying_change (k : Δ ⟶ Γ) :
    (underlying (Context.change a (shapeLock.map k)) (Context.change b (shapeLock.map k))).val =
      shapeLock.map k ≫ (underlying a b).val := by
  have w : ∀ (x y : shapeLock.obj Δ ⟶ paired.{u}), x = y →
      (FiberMap.term before x).val = (FiberMap.term before y).val := by
    intro x y h;subst y;rfl
  exact (w _ _ (Generic.parameter_pull a b k)).trans
    (FiberMap.change before _ (shapeLock.map k))

end Context.A8
end RSTT.Triangulated
