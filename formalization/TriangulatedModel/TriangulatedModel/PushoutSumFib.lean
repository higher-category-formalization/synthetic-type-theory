import TriangulatedModel.PushoutSum

/-!
# Fibrancy and smallness with a variable gluing path

The whole dependent sum is interpreted over the span context.
Its equivalence predicate is coded in the small universe. We
quantify over the large type of all small motives in the next
ambient level.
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


namespace VariableGlue
open Substitution Transport

variable (f : A ⟶ X) (g : A ⟶ Y) (Q : Replacement (rawSum f g))

variable [Fibration A.hom] [Fibration X.hom] [Fibration Y.hom]

attribute [local instance] Rule.input_fib

omit [Fibration X.hom] [Fibration Y.hom] in
theorem paths_fib : Fibration (paths f g Q).hom := by
  have h : Fibration (atPoint f g Q).hom := Identity.fibration _ _ _ _
  exact Products.fibration _ _

omit [Fibration A.hom] [Fibration X.hom] [Fibration Y.hom] in
theorem motive_display_fib : Fibration (motiveDisplay f g Q) :=
  (fibration_iff _).mpr ((fibrations _).of_isPullback
    (IsPullback.of_hasPullback _ _).flip ((fibration_iff _).mp (Motive.names_fib Q.q)))

theorem evidence_fib : Fibration (evidence f g Q) := by
  have h : Fibration (Section.allSections (motive f g Q)).hom :=
    Products.fibration _ _
  have t := Branches.after_fib (leftMap f g Q) (rightMap f g Q) (varied f g Q)
    (motive f g Q) (transport f g Q)
  exact Fibers.proof_fibration _

theorem all_fib : Fibration (all f g Q) := by
  have := evidence_fib f g Q
  have := motive_display_fib f g Q
  exact Products.fibration _ _

theorem sum_fib : Fibration (sum f g Q) := by
  have := all_fib f g Q
  have := paths_fib f g Q
  exact inferInstanceAs (Fibration (all f g Q ≫ (paths f g Q).hom))

omit [Fibration A.hom] [Fibration X.hom] [Fibration Y.hom] in
theorem evidence_code (ha : HasCode A.hom) (hx : HasCode X.hom)
    (hy : HasCode Y.hom) (hq : HasCode Q.q.hom) : HasCode (evidence f g Q) :=
  Codes.witness _ _ _ _ _ _ (Codes.input _ _ ha) (Codes.input _ _ hx)
    (Codes.input _ _ hy) (Codes.input _ _ hq) (motive_code f g Q)

theorem selected_trivial :
    trivialFibrations _ (pullback.fst (choice f g Q).left (all f g Q)) := by
  have h : Fibration (Section.allSections (motive f g Q)).hom := Products.fibration _ _
  have t := Branches.after_fib (leftMap f g Q) (rightMap f g Q) (varied f g Q)
    (motive f g Q) (transport f g Q)
  apply Products.pulled_trivial
  apply Fibers.unique
  exact Branches.at_point (leftMap f g Q) (rightMap f g Q) (varied f g Q)
    (motive f g Q) (transport f g Q) (operation f g Q) (selected f g Q)
    (below f g Q (pathVariable f g Q) (selected f g Q) (selected_path f g Q))

end VariableGlue
end HomotopyPushout
end RSTT.Triangulated
