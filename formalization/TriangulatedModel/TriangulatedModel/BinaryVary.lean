import TriangulatedModel.BinaryVariable

/-!
# Varying both injections

The dependent restriction is defined at every pair of maps.
The chosen pair selects a fiber where all its further pullbacks
have the dependent universal property.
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

namespace Binary
open Section

variable (X Y : Over B) (Q : Replacement (raw X Y)) (M : Over Q.q.left)

open Substitution
open VariableGlue (liftBase)
variable {K : Over B} (e : K ⟶ maps X Q.q) (d : K ⟶ maps Y Q.q)

def varied : CylinderCone (changed X Y K) :=
  ⟨arg K Q.q,pushout.desc (useMap e) (useMap d)
    (Over.OverMorphism.ext (initialIsInitial.hom_ext _ _)),arg_fib K Q.q⟩

theorem varied_left :
    inl (arg K X) (arg K Y) (varied X Y Q e d) = useMap e :=
  pushout.inl_desc _ _ _

theorem varied_right :
    inr (arg K X) (arg K Y) (varied X Y Q e d) = useMap d :=
  pushout.inr_desc _ _ _

variable [Fibration X.hom] [Fibration Y.hom]
  (T : Over K.left)
  (a : liftBase (K := K) T ≫ e = quoted (inl X Y Q) (VariableGlue.forget T))
  (b : liftBase (K := K) T ≫ d = quoted (inr X Y Q) (VariableGlue.forget T))

include a b

theorem stable_at :
    trivialCofibrations _ (sub T (varied X Y Q e d).i) := by
  have w : sub T (varied X Y Q e d).i = sub T (pull X Y Q K).i := by
    apply (pulled (arg K X) (arg K Y) T).hom_ext
    · rw [← sub_comp,← sub_comp]
      change sub T (inl (arg K X) (arg K Y) (varied X Y Q e d)) = sub T (inl (arg K X) (arg K Y) (pull X Y Q K))
      rw [varied_left,inl_change]
      exact selected (inl X Y Q) e T a
    · rw [← sub_comp,← sub_comp]
      change sub T (inr (arg K X) (arg K Y) (varied X Y Q e d)) = sub T (inr (arg K X) (arg K Y) (pull X Y Q K))
      rw [varied_right,inr_change]
      exact selected (inr X Y Q) d T b
  have := arg_fib K X
  have := arg_fib K Y
  rw [w]
  exact stable (pull X Y Q K).i (sharp_raw (arg K X) (arg K Y)) (sharp _) T

theorem stable_below (W : Over K.left) (j : W ⟶ T) :
    trivialCofibrations _ (sub W (varied X Y Q e d).i) := by
  apply stable_at
  all_goals
    let k : VariableGlue.forget (K := K) W ⟶ VariableGlue.forget (K := K) T :=
      Over.homMk j.left (by
        change j.left ≫ T.hom ≫ K.hom = W.hom ≫ K.hom
        rw [← Category.assoc,Over.w])
    have t : k ≫ liftBase (K := K) T = liftBase (K := K) W := Over.OverMorphism.ext (Over.w j)
    first | rw [← t,Category.assoc,a,quoted_change] | rw [← t,Category.assoc,b,quoted_change]

theorem isEquiv (M : Over (arg K Q.q).left) [Fibration M.hom] :
    ∃ w, w ≫ Fibers.proof
      (restriction (arg K X) (arg K Y) (varied X Y Q e d) M) = T.hom := by
  have := arg_fib K X
  have := arg_fib K Y
  exact inhabit (arg K X) (arg K Y) (varied X Y Q e d) M T (stable_below X Y Q e d T a b)

end Binary
end HomotopyPushout
end RSTT.Triangulated
