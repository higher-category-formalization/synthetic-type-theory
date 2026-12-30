import TriangulatedModel.BinaryChoice

/-!
# The dependent pair of injections and their eliminator

Abstract the equivalence witness over all small motives. Pair this
with the right injection, then with the left one. The family in
the final component depends on both preceding entries.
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
variable {B : Cubes.{u+1}}

namespace Binary
open Section

namespace Rule
open Substitution
open VariableGlue (liftBase)
variable (X Y : Over B) (Q : Replacement (raw X Y))
  [Fibration X.hom] [Fibration Y.hom]


def predicate : Context.Family (motives X Y Q).total :=
  ⟨⟨_,_,evidence X Y Q,evidence_fib X Y Q⟩,𝟙 _⟩

abbrev body := (motives X Y Q).pi (predicate X Y Q)
abbrev tail := (R X Y Q).sigma (body X Y Q)
abbrev type := (L X Y Q).sigma (tail X Y Q)
abbrev selectedProof := (predicate X Y Q).pull ((motives X Y Q).lift (enter X Y Q))

def witness : (selectedProof X Y Q).Value :=
  ⟨(exists_witness X Y Q).choose,
    (exists_witness X Y Q).choose_spec.trans (Category.comp_id _).symm⟩

abbrev abstraction := (args X Y Q).lam (selectedProof X Y Q) (witness X Y Q)

theorem apply_beta (d : (args X Y Q).Value) :
    ((args X Y Q).app (selectedProof X Y Q) (abstraction X Y Q) d).val =
      (args X Y Q).graph d ≫ (exists_witness X Y Q).choose := by
  rw [abstraction,Context.Family.app_beta]
  rfl

abbrev rightType := (R X Y Q).pull (withL X Y Q)
abbrev proofFamily := (body X Y Q).pull ((R X Y Q).lift (withL X Y Q))
abbrev withR := (rightType X Y Q).graph (rTerm X Y Q)

theorem name_both :
    withR X Y Q ≫ (R X Y Q).lift (withL X Y Q) = enter X Y Q := by
  apply (R X Y Q).square.hom_ext
  · rw [Category.assoc,Context.Family.lift_coord]
    exact ((rightType X Y Q).graph_coord (rTerm X Y Q)).trans
      ((R X Y Q).pair_coord _ _).symm
  · rw [Category.assoc,Context.Family.lift_projection]
    exact ((rightType X Y Q).graph_projection_assoc (rTerm X Y Q) _).trans
      ((R X Y Q).pair_projection _ _).symm

def proofTerm : ((proofFamily X Y Q).pull (withR X Y Q)).Value :=
  ⟨(abstraction X Y Q).val,by
    refine (abstraction X Y Q).2.trans ?_
    refine ((motives X Y Q).encode_pull (predicate X Y Q) (enter X Y Q)).trans ?_
    change enter X Y Q ≫ (body X Y Q).name =
      withR X Y Q ≫ (R X Y Q).lift _ ≫ (body X Y Q).name
    rw [← Category.assoc,name_both]⟩

abbrev pairTerm :=
  (rightType X Y Q).pack (proofFamily X Y Q) (rTerm X Y Q) (proofTerm X Y Q)

def tailTerm : ((tail X Y Q).pull (withL X Y Q)).Value :=
  ⟨(pairTerm X Y Q).val,(pairTerm X Y Q).2.trans
    ((R X Y Q).encode_pull (body X Y Q) (withL X Y Q))⟩

def term : (type X Y Q).Value :=
  (L X Y Q).pack (tail X Y Q) (lTerm X Y Q) (tailTerm X Y Q)

theorem left_beta :
    (L X Y Q).first (tail X Y Q) (term X Y Q) = lTerm X Y Q :=
  Context.Family.first_beta _ _ _ _

theorem tail_beta :
    ((L X Y Q).second (tail X Y Q) (term X Y Q)).val = (pairTerm X Y Q).val :=
  Context.Family.second_beta _ _ _ _

theorem right_beta :
    (rightType X Y Q).first (proofFamily X Y Q) (pairTerm X Y Q) = rTerm X Y Q :=
  Context.Family.first_beta _ _ _ _

theorem proof_beta :
    ((rightType X Y Q).second (proofFamily X Y Q) (pairTerm X Y Q)).val =
      (abstraction X Y Q).val :=
  Context.Family.second_beta _ _ _ _

theorem change {C : Cubes.{u+1}} (k : C ⟶ B) :
    ((L X Y Q).pull k).pack ((tail X Y Q).pull ((L X Y Q).lift k))
      (Context.substitute (lTerm X Y Q) k)
      ((L X Y Q).secondChange (tail X Y Q) (lTerm X Y Q) (tailTerm X Y Q) k) =
    (L X Y Q).sumChange (tail X Y Q) (term X Y Q) k :=
  Context.Family.pack_pull _ _ _ _ _

end Rule
end Binary
end HomotopyPushout
end RSTT.Triangulated
