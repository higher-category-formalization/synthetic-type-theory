import TriangulatedModel.BranchLabels

/-!
# The geometric family as a dependent sum of products

The two branch sections and the dependent product of the lift
displays determine, and are determined by, the geometric triple
on the cylinder after any substitution.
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
variable (f : A ⟶ X) (g : A ⟶ Y) (Q : CylinderCone (rawSum f g))
  (M : Over Q.q.left)

open MonoidalCategory
variable {K : Over B}

theorem unpack_injective :
    Function.Injective (unpack f g Q M (K := K)) := by
  intro m n w
  have h : m ≫ sides f g Q M = n ≫ sides f g Q M :=
    param_ext f g Q M (congrArg Datum.l w) (congrArg Datum.r w)
  have t : pathVal f g Q M m = pathVal f g Q M n :=
    uncurry_injective (congrArg Datum.track w)
  apply Family.identify _ _ h
  apply (IsPullback.of_hasPullback (Identity.boundary M.hom).π
    (Route.problemAt Q.q.hom M.hom (along Q.q.hom M.hom))).hom_ext t
  exact (Family.read_over _ _ m).trans
    ((congrArg (fun z => changeBase z A ≫ label f g Q M) h).trans (Family.read_over _ _ n).symm)

theorem unpack_surjective :
    Function.Surjective (unpack f g Q M (K := K)) := by
  intro d
  let h := param f g Q M d.l d.r
  let x := changeBase h A ≫ label f g Q M
  have l : endPoint false _ ≫ d.track = x ≫ initialValue Q.q.hom M.hom := by
    unfold x h
    rw [label_start,param_l,d.source]
  have r : endPoint true _ ≫ d.track = x ≫ endpoint Q.q.hom M.hom := by
    unfold x h
    rw [label_end,param_r,d.target]
  have e : curry (d.track ≫ M.hom) = x ≫ route Q.q.hom M.hom := by
    unfold x
    rw [d.over,label_curve]
  obtain ⟨a,⟨u,v⟩,_⟩ := pose_lift Q.q.hom M.hom x d.track l r e
  obtain ⟨m,⟨c,b⟩,_⟩ := Family.produce (label f g Q M) (Lift Q.q.hom M.hom) h a u
  refine ⟨m,?_⟩
  apply Datum.ext
  · exact (congrArg (· ≫ Branches.l f g Q M) c).trans (param_l _ _ _ _ _ _)
  · exact (congrArg (· ≫ Branches.r f g Q M) c).trans (param_r _ _ _ _ _ _)
  · have q : pathVal f g Q M m = curry d.track :=
      (congrArg (· ≫ Route.path Q.q.hom M.hom (along Q.q.hom M.hom)) b).trans v
    exact (congrArg (fun z => uncurry z) q).trans (uncurry_curry _)

def triplesEquiv : (K ⟶ lifts f g Q M) ≃ Datum f g Q M K :=
  Equiv.ofBijective _ ⟨unpack_injective _ _ _ _,unpack_surjective _ _ _ _⟩

variable {L : Over B} (j : K ⟶ L) (m : L ⟶ lifts f g Q M)

theorem unpack_change :
    (unpack f g Q M (j ≫ m)).track = weight ◁ changeBase j A ≫ (unpack f g Q M m).track := by
  dsimp only [unpack,pathVal,morph]
  rw [Family.read_natural,Category.assoc,uncurry_natural_left]

end Branches
end HomotopyPushout
end RSTT.Triangulated
