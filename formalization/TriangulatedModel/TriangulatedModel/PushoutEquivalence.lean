import TriangulatedModel.BranchComparison

/-!
# Internal equivalence of dependent pushout restriction

Evaluate on the two branches. On the overlap, transport the first
value to the target and compare it with the second by the action
on the lifted gluing path. This map is a weak equivalence and has
an internal equivalence witness.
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
variable {B : Cubes.{u}} {A X Y Z : Over B}


namespace Branches
open Section Transport MonoidalClosed
section General
variable (f : A ⟶ X) (g : A ⟶ Y) (Q : CylinderCone (rawSum f g))
  (M : Over Q.q.left)

variable (c : Carry Q.q.hom M.hom) (a : Action Q.q.hom M.hom c)

abbrev evaluated : allSections M ⟶ lifts f g Q M :=
  Section.restrict Q.i M ≫ rearrange f g Q M

abbrev comparison : lifts f g Q M ⟶ after f g Q M c :=
  Family.applyMap (label f g Q M) a.map

def restriction : allSections M ⟶ after f g Q M c :=
  evaluated f g Q M ≫ comparison f g Q M c a

variable [Fibration A.hom] [Fibration X.hom] [Fibration Y.hom] [Fibration M.hom]

omit [Fibration A.hom] in
theorem pair_fib : Fibration (pair f g Q M).hom := by
  have t : Fibration (lhs f g Q M).hom := atMap_fibration _ M (sharp X)
  have u : Fibration (rhs f g Q M).hom := atMap_fibration _ M (sharp Y)
  have w : Fibration (second (lhs f g Q M) (rhs f g Q M)) := (fibration_iff _).mpr
    ((fibrations _).of_isPullback (IsPullback.of_hasPullback _ _) (mem_fibrations _))
  exact inferInstanceAs (Fibration (second (lhs f g Q M) (rhs f g Q M) ≫ (rhs f g Q M).hom))

theorem after_fib : Fibration (after f g Q M c).hom := by
  have := pair_fib f g Q M
  have := Route.fib (Transport.fixed Q.q.hom M.hom c)
  exact Family.bundle_fib _

omit [Fibration A.hom] [Fibration X.hom] [Fibration Y.hom] in
theorem comparison_weak : WeakEquivalence (comparison f g Q M c a).left := by
  have := Route.fib (along Q.q.hom M.hom)
  have := Route.fib (Transport.fixed Q.q.hom M.hom c)
  have := action_weak Q.q.hom M.hom c a
  exact Family.applyMap_weak _ _

end General

variable (f : A ⟶ X) (g : A ⟶ Y) (Q : Replacement (rawSum f g))
  (M : Over Q.q.left) (c : Carry Q.q.hom M.hom) (a : Action Q.q.hom M.hom c)
  [Fibration A.hom] [Fibration X.hom] [Fibration Y.hom] [Fibration M.hom]

theorem restriction_weak : WeakEquivalence (restriction f g Q M c a).left := by
  have := ((mem_trivialFibrations_iff _).mp (geometric f g Q M)).2
  have h : IsIso (rearrange f g Q M).left :=
    inferInstanceAs (IsIso ((Over.forget B).map (rearrange f g Q M)))
  have := comparison_weak f g Q M c a
  exact inferInstanceAs (WeakEquivalence
    (((Section.restrict Q.i M).left ≫ (rearrange f g Q M).left) ≫ (comparison f g Q M c a).left))

theorem equivalence :
    ∃ e : B ⟶ Fibers.isEquiv (restriction f g Q M c a),
      e ≫ Fibers.proof (restriction f g Q M c a) = 𝟙 _ := by
  have := after_fib f g Q M c
  have : Fibration (allSections M).hom := Products.fibration Q.q.hom M.hom
  have := restriction_weak f g Q M c a
  exact (Fibers.detects _ _).mpr (Fibers.total _ _)

theorem witnesses {W : Cubes.{u}} (x : W ⟶ B) :
    trivialFibrations _ (pullback.fst x (Fibers.proof (restriction f g Q M c a))) := by
  have := after_fib f g Q M c
  have : Fibration (allSections M).hom := Products.fibration Q.q.hom M.hom
  have := restriction_weak f g Q M c a
  exact Fibers.unique _ _ (Fibers.total _ _)

end Branches
end HomotopyPushout
end RSTT.Triangulated
