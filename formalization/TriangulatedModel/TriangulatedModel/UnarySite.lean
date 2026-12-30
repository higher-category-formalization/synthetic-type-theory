import TriangulatedModel.UnaryBounds
import TriangulatedModel.SplitSimplicialCodes

/-!
# Varying the function, argument and small simplicial target

The parameter type is the right-associated product of interval
maps, interval points and the split sum of a small type and its
simpliciality evidence. The local predicate itself is small.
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
variable {X : Cubes.{u+1}} (f : (fn X).Value) (i : X ⟶ interval) (D : Family X)

theorem bounded (b : D.d.Bounded) : (localType f i D).d.Bounded := by
  have h : Universe.IsSmall (constraints f i).hom :=
    Universe.small_pullback (both f i).square (small.identity.sigma small.identity)
  have k : Universe.IsSmall (display D).hom := Universe.small_pullback D.square b
  exact Universe.small_isEquiv k
    (Universe.small_pi h (Universe.small_pullback (IsPullback.of_hasPullback _ _) k))
    (constantMap (constraints f i) (display D))

abbrev pairType (A B : Family X) := A.sigma (B.pull A.projection)

def second (A B : Family X) (z : (pairType A B).Value) : B.Value :=
  ⟨(A.second _ z).val,by
    refine (A.second _ z).2.trans ?_
    exact A.graph_projection_assoc _ B.name⟩

abbrev rest (X : Cubes.{u+1}) := pairType (I X) (SimplicialUniverse.type X)
abbrev site (X : Cubes.{u+1}) := pairType (fn X) (rest X)

theorem site_pull {Y : Cubes.{u+1}} (p : Y ⟶ X) :
    site Y = (site X).pull p :=
  const_pull (fn_pull p) (const_pull (congrArg (Family.mk axis)
    (terminalIsTerminal.hom_ext _ _)) (SimplicialUniverse.type_pull p))

def generic (X : Cubes.{u+1}) : (site (site X).total).Value :=
  ⟨(site X).coord,by
    exact (site X).square.w.trans
      (eq_of_heq (Family.mk.inj (site_pull (site X).projection)).2).symm⟩

variable (z : (site X).Value)

abbrev mapAt := (fn X).first _ z
abbrev dataAt := second (fn X) (rest X) z
abbrev indexAt : X ⟶ interval := ((I X).first _ (dataAt z)).val
abbrev codeAt := second (I X) (SimplicialUniverse.type X) (dataAt z)
abbrev modelAt := SimplicialUniverse.decodeTerm (codeAt z)

abbrev predicate := localType (mapAt z) (indexAt z) (modelAt z)

theorem predicate_small : (predicate z).d.Bounded :=
  bounded _ _ _ Display.decode_bounded

def predicateCode := (predicate z).classify (predicate_small z)

theorem predicate_trivial : trivialFibrations _ (predicate z).projection :=
  local_trivial _ _ _

end Unary
end StrictFlat
end Context
end RSTT.Triangulated
