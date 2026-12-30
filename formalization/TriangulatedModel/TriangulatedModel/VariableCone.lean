import TriangulatedModel.VariableCylinder
import TriangulatedModel.SubstitutePushout

/-!
# Comparing variable and canonical gluing after restriction

The domain is the double cylinder of the substituted span.
The new map still has the two fixed injections. If the parameter
restricts the glue to the canonical path, the changed comparison
is a trivial cofibration.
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

namespace VariableGlue
open MonoidalCategory MonoidalClosed Section
variable (f : A ⟶ X) (g : A ⟶ Y) (Q : Replacement (rawSum f g))
  {K L : Over B}

open Substitution

variable (e : K ⟶ paths f g Q)

def mapOver : Substitution.target K f g ⟶ arg K Q.q :=
  Over.homMk (pullback.lift (first K _) (map f g Q e) (map_over _ _ _ _).symm)
    (pullback.lift_fst _ _ _)

theorem mapOver_value : (mapOver f g Q e).left ≫ second K Q.q = map f g Q e :=
  pullback.lift_snd _ _ _

def cone : CylinderCone (changed K f g) :=
  ⟨arg K Q.q,toChangedBase K f g ≫ mapOver f g Q e,arg_fib K Q.q⟩

theorem cone_left :
    inl (arrow K f) (arrow K g) (cone f g Q e) = arrow K (inl f g Q) := by
  change l K f g ≫ toChangedBase K f g ≫ mapOver f g Q e = _
  rw [← Category.assoc,to_left]
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact (Over.w _).trans (Over.w _).symm
  · change (sub K (left f g) ≫ (mapOver f g Q e).left) ≫ second K Q.q =
      sub K (inl f g Q) ≫ second K Q.q
    rw [Category.assoc,mapOver_value,map_left,act_second]

theorem cone_right :
    inr (arrow K f) (arrow K g) (cone f g Q e) = arrow K (inr f g Q) := by
  change r K f g ≫ toChangedBase K f g ≫ mapOver f g Q e = _
  rw [← Category.assoc,to_right]
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact (Over.w _).trans (Over.w _).symm
  · change (sub K (right f g) ≫ (mapOver f g Q e).left) ≫ second K Q.q =
      sub K (inr f g Q) ≫ second K Q.q
    rw [Category.assoc,mapOver_value,map_right,act_second]

theorem cone_path :
    pathMap (arrow K f) (arrow K g) (cone f g Q e) ≫ second K Q.q = cylinder f g Q e := by
  change ((j K f g).left ≫ (toChangedBase K f g).left ≫ (mapOver f g Q e).left) ≫
    second K Q.q = _
  rw [← Category.assoc,path_value,Category.assoc,mapOver_value,map_tube]

abbrev forget (W : Over K.left) : Over B := Over.mk (W.hom ≫ K.hom)

abbrev liftBase (W : Over K.left) : forget (K := K) W ⟶ K :=
  Over.homMk W.hom rfl

theorem at_chosen (W : Over K.left)
    (h : liftBase (K := K) W ≫ e = chosen f g Q (forget W)) :
    sub W (mapOver f g Q e) = sub W (arrow K Q.i) := by
  let p := Substitution.target K f g
  let s := second W p
  let v := first W p
  let d := second K (rawSum f g)
  have t : (v ≫ W.hom) ≫ K.hom = (s ≫ d) ≫ (rawSum f g).hom := by
    have e' : v ≫ W.hom = s ≫ first K (rawSum f g) := pullback.condition
    rw [e',Category.assoc,pullback.condition,Category.assoc]
  let u : pullback W.hom p.hom ⟶ pullback (forget (K := K) W).hom (rawSum f g).hom :=
    pullback.lift v (s ≫ d) ((Category.assoc _ _ _).symm.trans t)
  have w : u ≫ changeBase (liftBase (K := K) W) (rawSum f g) = s := by
    apply pullback.hom_ext
    · rw [Category.assoc,change_first,← Category.assoc]
      exact (congrArg (· ≫ W.hom) (pullback.lift_fst _ _ _)).trans pullback.condition
    · rw [Category.assoc,change_second]
      exact pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · rw [act_first,act_first]
  · rw [act_second,act_second]
    apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc s]
      exact congrArg (s ≫ ·) ((Over.w (mapOver f g Q e)).trans (Over.w (arrow K Q.i)).symm)
    · change (s ≫ (mapOver f g Q e).left) ≫ second K Q.q =
        (s ≫ sub K Q.i) ≫ second K Q.q
      rw [Category.assoc,mapOver_value,Category.assoc s,act_second]
      calc
        _ = u ≫ changeBase (liftBase (K := K) W) (rawSum f g) ≫ map f g Q e := by
          rw [← Category.assoc,w]
        _ = _ := by
          rw [map_natural,h,map_chosen,← Category.assoc]
          exact (congrArg (· ≫ Q.i.left) (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _)

end VariableGlue
end HomotopyPushout
end RSTT.Triangulated
