import TriangulatedModel.TriangleRestriction

/-!
# Applying the triangle to the comparison between the two proofs at zero

The term is obtained by the path action of the open triangle. Both
endpoint restrictions and its computation as a reflexive path are
checked in the given family.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 85000
attribute [local instance] kanQuillenModelCategory


namespace A2.Restriction

def action {X : Cubes.{u}} (D B : Family X) (f : (B.pull D.projection).Value)
    (x y : D.Value) (e : x = y) :=
  D.ap B f x y (byEquality D x y e)

theorem ap_equal {X : Cubes.{u}} (D B : Family X) (f : (B.pull D.projection).Value)
    (x y : D.Value) (e : x = y) :
    (action D B f x y e).val = (B.refl (D.atArg B f x)).val := by
  subst y
  exact congrArg Subtype.val (D.ap_refl B f x)

variable {X : Cubes.{u}} (A : Family (first X)) (t : (triangleType A).Value)

structure WithComputation (B : Family X) (a b : B.Value) where
  term : (B.identity a b).Value
  computation : term.val = a.val ≫ Identity.refl B.d.p

def compared (D B : Family X) (f : (B.pull D.projection).Value)
    (x y : D.Value) (e : x = y) {a b : B.Value}
    (l : D.atArg B f x = a) (r : D.atArg B f y = b) : WithComputation B a b := by
  subst a
  subst b
  exact ⟨action D B f x y e,ap_equal D B f x y e⟩

def commonTerm : WithComputation (atZero A) (start A (sideSection A t)) (start A (diagSection A t)) :=
  compared (L X) (atZero A) (atOrigin A t) (atBottom X) (atSelf X) (proof_eq X)
    (start_left A t) (start_right A t)

abbrev startPath := (atZero A).identity (start A (sideSection A t)) (start A (diagSection A t))

def align (B : Family X) {a b c d : B.Value} (e : a = c) (f : b = d)
    (p : (B.identity a b).Value) : (B.identity c d).Value :=
  ⟨p.val,p.2.trans (eq_of_heq (Family.mk.inj (congrArg₂ B.identity e f)).2)⟩

abbrev path : (startPath A t).Value := (commonTerm A t).term

theorem start_value :
    (path A t).val ≫ Contracts.src A.d.p = (start A (sideSection A t)).val :=
  (atZero A).path_left (start A (sideSection A t)) (start A (diagSection A t)) (path A t)

theorem end_value :
    (path A t).val ≫ Contracts.tgt A.d.p = (start A (diagSection A t)).val :=
  (atZero A).path_right (start A (sideSection A t)) (start A (diagSection A t)) (path A t)

theorem path_refl : (path A t).val = (start A (sideSection A t)).val ≫ Identity.refl A.d.p :=
  (commonTerm A t).computation

end A2.Restriction
end RSTT.Triangulated.Context
