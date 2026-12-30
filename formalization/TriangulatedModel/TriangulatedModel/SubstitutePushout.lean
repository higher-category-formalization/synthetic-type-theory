import TriangulatedModel.SubstituteCylinder

/-!
# Substitution of a chosen replacement and its constructors

Keep the chosen small replacement. Over any new parameter space its
pullback is an injective replacement of the pulled-back cylinder.
Both injections and the gluing map commute with the comparison.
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

namespace Substitution
variable (K : Over B) (f : A ⟶ X) (g : A ⟶ Y)

open MonoidalCategory

theorem arg_fib (X : Over B) [Fibration X.hom] : Fibration (arg K X).hom :=
  (fibration_iff _).mpr ((fibrations _).of_isPullback
    (IsPullback.of_hasPullback K.hom X.hom).flip (mem_fibrations X.hom))

variable (Q : Replacement (rawSum f g)) [Fibration A.hom] [Fibration X.hom] [Fibration Y.hom]

def pull : Replacement (changed K f g) := by
  have w := stable Q.i (raw_sharp f g (sharp A) (sharp X) (sharp Y)) (sharp Q.q) K
  obtain ⟨c,u⟩ := (mem_trivialCofibrations_iff _).mp w
  have : Mono (arrow K Q.i).left := (cof_iff _).mp c
  have : WeakEquivalence (arrow K Q.i).left := u
  exact ⟨arg K Q.q,toChangedBase K f g ≫ arrow K Q.i,
    inferInstanceAs (Mono ((toChangedBase K f g).left ≫ (arrow K Q.i).left)),
    inferInstanceAs (WeakEquivalence ((toChangedBase K f g).left ≫ (arrow K Q.i).left)),
    arg_fib K Q.q⟩

theorem inl_change :
    inl (arrow K f) (arrow K g) (pull K f g Q) = arrow K (inl f g Q) := by
  change l K f g ≫ toChangedBase K f g ≫ arrow K Q.i = _
  rw [← Category.assoc,to_left]
  exact Over.OverMorphism.ext (sub_comp K (left f g) Q.i).symm

theorem inr_change :
    inr (arrow K f) (arrow K g) (pull K f g Q) = arrow K (inr f g Q) := by
  change r K f g ≫ toChangedBase K f g ≫ arrow K Q.i = _
  rw [← Category.assoc,to_right]
  exact Over.OverMorphism.ext (sub_comp K (right f g) Q.i).symm

theorem change_path :
    pathMap (arrow K f) (arrow K g) (pull K f g Q) =
      (unfoldCyl K A).hom ≫ sub K (joint f g ≫ Q.i) := by
  change (j K f g).left ≫ (toChangedBase K f g).left ≫ sub K Q.i = _
  rw [← Category.assoc,path_value,tube,Category.assoc,sub_comp K (joint f g) Q.i]

theorem path_project :
    pathMap (arrow K f) (arrow K g) (pull K f g Q) ≫ second K Q.q =
      weight ◁ second K A ≫ pathMap f g Q := by
  rw [change_path,Category.assoc,act_second,← Category.assoc,cyl_image]

end Substitution
end HomotopyPushout
end RSTT.Triangulated
