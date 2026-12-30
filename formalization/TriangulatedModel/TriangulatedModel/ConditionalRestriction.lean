import TriangulatedModel.VariableCone
import TriangulatedModel.PushoutComponents

/-!
# Equivalence at the specified gluing parameter

The restriction map is defined even at a variable gluing path.
The proof of equivalence only needs acyclicity after substitution
along the chosen path. The other two factors are equivalences
over the whole parameter space.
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
open Section Transport

variable (f : A ⟶ X) (g : A ⟶ Y) (Q : CylinderCone (rawSum f g))
    (M : Over Q.q.left) (c : Carry Q.q.hom M.hom) (a : Action Q.q.hom M.hom c)
    [Fibration A.hom] [Fibration X.hom] [Fibration Y.hom] [Fibration M.hom]

theorem lifts_fib : Fibration (lifts f g Q M).hom := by
  have := pair_fib f g Q M
  have := Route.fib (along Q.q.hom M.hom)
  exact Family.bundle_fib _

theorem at_point (T : Over B)
    (h : ∀ (K : Over B) (_ : K ⟶ T), trivialCofibrations _ (sub K Q.i)) :
    WeakEquivalence (sub T (restriction f g Q M c a)) := by
  have := ((mem_trivialFibrations_iff _).mp (restrict_at Q.i M T h)).2
  have := lifts_fib f g Q M
  have := after_fib f g Q M c
  have := atMap_fibration Q.i M (raw_sharp _ _ (sharp _) (sharp _) (sharp _))
  have : IsIso (rearrange f g Q M).left :=
    inferInstanceAs (IsIso ((Over.forget B).map (rearrange f g Q M)))
  have := comparison_weak f g Q M c a
  have : WeakEquivalence (sub T (comparison f g Q M c a)) := Fibers.total T.hom _
  have : WeakEquivalence (sub T (rearrange f g Q M)) := Fibers.total T.hom _
  rw [restriction,sub_comp,evaluated,sub_comp]
  infer_instance

theorem inhabit (T : Over B)
    (h : ∀ (K : Over B) (_ : K ⟶ T), trivialCofibrations _ (sub K Q.i)) :
    ∃ b : T.left ⟶ Fibers.isEquiv (restriction f g Q M c a),
      b ≫ Fibers.proof (restriction f g Q M c a) = T.hom := by
  have := after_fib f g Q M c
  have : Fibration (allSections M).hom := Products.fibration Q.q.hom M.hom
  exact (Fibers.detects _ _).mpr (at_point _ _ _ _ _ _ T h)

end Branches

namespace VariableGlue
open Substitution
variable (f : A ⟶ X) (g : A ⟶ Y) (Q : Replacement (rawSum f g))
    [Fibration A.hom] [Fibration X.hom] [Fibration Y.hom]
    {K : Over B} (e : K ⟶ paths f g Q)

theorem acyclic_at (W : Over K.left)
    (h : liftBase (K := K) W ≫ e = chosen f g Q (forget W)) :
    trivialCofibrations _ (sub W (cone f g Q e).i) := by
  have := arg_fib K A
  have := arg_fib K X
  have := arg_fib K Y
  have s := stable (pull K f g Q).i
    (raw_sharp (arrow K f) (arrow K g) (sharp _) (sharp _) (sharp _)) (sharp _) W
  change trivialCofibrations _ (sub W (toChangedBase K f g ≫ mapOver f g Q e))
  rw [sub_comp,at_chosen f g Q e W h,← sub_comp]
  exact s

theorem below (T : Over K.left)
    (h : liftBase (K := K) T ≫ e = chosen f g Q (forget T)) (W : Over K.left) (j : W ⟶ T) :
    trivialCofibrations _ (sub W (cone f g Q e).i) := by
  apply acyclic_at
  let k : forget (K := K) W ⟶ forget (K := K) T :=
    Over.homMk j.left (by
      change j.left ≫ T.hom ≫ K.hom = W.hom ≫ K.hom
      rw [← Category.assoc,Over.w])
  have t : k ≫ liftBase (K := K) T = liftBase (K := K) W := Over.OverMorphism.ext (Over.w j)
  rw [← t,Category.assoc,h,chosen_change]

end VariableGlue
end HomotopyPushout
end RSTT.Triangulated
