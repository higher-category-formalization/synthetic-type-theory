import TriangulatedModel.SubstitutePushout

/-!
# Size of the pushout equivalence

The restrictions, their joint identity type and the equivalence
witness are small whenever the span, chosen replacement, and
motive are coded in the same universe.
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
variable {B : Cubes.{u+1}} {A X Y Z : Over B}

open Branches Transport

namespace Codes

theorem input (K X : Over B) (sx : HasCode X.hom) :
    HasCode (Substitution.arg K X).hom :=
  sx.pull (IsPullback.of_hasPullback K.hom X.hom).flip

theorem side (i : A ⟶ X) (M : Over X.left) (ha : HasCode A.hom) (hm : HasCode M.hom) :
    HasCode (Section.atMap i M).hom :=
  ha.pi (hm.pull (IsPullback.of_hasPullback i.left M.hom).flip)

variable (f : A ⟶ X) (g : A ⟶ Y) (Q : CylinderCone (rawSum f g))
    (M : Over Q.q.left) (c : Carry Q.q.hom M.hom) (a : Action Q.q.hom M.hom c)

theorem pair_code (hx : HasCode X.hom) (hy : HasCode Y.hom) (hm : HasCode M.hom) :
    HasCode (Branches.pair f g Q M).hom :=
  (side (inr f g Q) M hy hm).sigma
    ((side (inl f g Q) M hx hm).pull
      (IsPullback.of_hasPullback (lhs f g Q M).hom (rhs f g Q M).hom))

theorem equality (hm : HasCode M.hom) : HasCode (EqAfter Q.q.hom M.hom c).hom :=
  hm.extension (Identity.boundary M.hom) small_pathWeight
    (Route.problemAt Q.q.hom M.hom (Transport.fixed Q.q.hom M.hom c))

theorem data_code (ha : HasCode A.hom) (hx : HasCode X.hom) (hy : HasCode Y.hom)
    (hm : HasCode M.hom) : HasCode (after f g Q M c).hom :=
  (pair_code f g Q M hx hy hm).sigma
    ((input (Branches.pair f g Q M) A ha).pi
      ((equality f g Q M c hm).pull
        (IsPullback.of_hasPullback (label f g Q M) (EqAfter Q.q.hom M.hom c).hom).flip))

theorem witness (ha : HasCode A.hom) (hx : HasCode X.hom) (hy : HasCode Y.hom)
    (hq : HasCode Q.q.hom) (hm : HasCode M.hom) :
    HasCode (Fibers.proof (restriction f g Q M c a)) := by
  have hs : HasCode (Section.allSections M).hom := hq.pi hm
  have ht := data_code f g Q M c ha hx hy hm
  obtain ⟨s,h⟩ := (recognized _).mp hs
  obtain ⟨t,k⟩ := (recognized _).mp ht
  exact (recognized _).mpr ⟨small_isEquiv s t _, Fibers.proof_fibration _⟩

end Codes
end HomotopyPushout
end RSTT.Triangulated
