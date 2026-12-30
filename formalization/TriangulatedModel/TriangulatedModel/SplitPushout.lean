import TriangulatedModel.PushoutSumFib
import TriangulatedModel.Pairs
import TriangulatedModel.Functions

/-!
# The split dependent sum and product for pushout elimination

Use the local-universe operations of the model. The motive family
is formed with a free gluing parameter. In the second component we
substitute the actual gluing term and abstract over motives. The two
projections and application compute, and the pair commutes with
substitution.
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

namespace SplitRule
open Context

variable [Fibration A.hom] [Fibration X.hom] [Fibration Y.hom]

def glueType : Context.Family B :=
  ⟨⟨_,_,(paths f g Q).hom,paths_fib f g Q⟩,𝟙 _⟩

def glueTerm : (glueType f g Q).Value := ⟨(choice f g Q).left,Over.w (choice f g Q)⟩

def motives : Context.Family (glueType f g Q).total :=
  ⟨⟨_,_,motiveDisplay f g Q,motive_display_fib f g Q⟩,(glueType f g Q).coord⟩

def predicate : Context.Family (motives f g Q).total :=
  ⟨⟨_,_,evidence f g Q,evidence_fib f g Q⟩,(motives f g Q).coord⟩

abbrev body := (motives f g Q).pi (predicate f g Q)
abbrev type := (glueType f g Q).sigma (body f g Q)
abbrev enter := (glueType f g Q).graph (glueTerm f g Q)

abbrev arg := (motives f g Q).pull (enter f g Q)
abbrev result := (predicate f g Q).pull ((motives f g Q).lift (enter f g Q))

omit [Fibration X.hom] [Fibration Y.hom] in
theorem arg_name : (arg f g Q).name = (choice f g Q).left :=
  (glueType f g Q).graph_coord (glueTerm f g Q)

theorem result_name : (result f g Q).name = (arg f g Q).coord :=
  (motives f g Q).lift_coord (enter f g Q)

def selectedArg : (arg f g Q).total ⟶ (selected f g Q).left :=
  pullback.lift (arg f g Q).projection (arg f g Q).coord (by
    rw [← arg_name]
    exact (arg f g Q).square.w.symm)

omit [Fibration X.hom] [Fibration Y.hom] in
theorem selectedArg_over :
    selectedArg f g Q ≫ (selected f g Q).hom = (arg f g Q).coord := pullback.lift_snd _ _ _

def witness : (result f g Q).Value :=
  ⟨selectedArg f g Q ≫ (selected_inhabited f g Q).choose,by
    change (_ ≫ _) ≫ evidence f g Q = (result f g Q).name
    rw [Category.assoc,(selected_inhabited f g Q).choose_spec,selectedArg_over,result_name]⟩

abbrev lambda := (arg f g Q).lam (result f g Q) (witness f g Q)
def component : ((body f g Q).pull (enter f g Q)).Value :=
  ⟨(lambda f g Q).val,(lambda f g Q).property.trans
    ((motives f g Q).encode_pull (predicate f g Q) (enter f g Q))⟩

def term : (type f g Q).Value :=
  (glueType f g Q).pack (body f g Q) (glueTerm f g Q) (component f g Q)

theorem first_beta :
    (glueType f g Q).first (body f g Q) (term f g Q) = glueTerm f g Q :=
  Context.Family.first_beta _ _ _ _

theorem second_beta :
    ((glueType f g Q).second (body f g Q) (term f g Q)).val = (lambda f g Q).val :=
  Context.Family.second_beta _ _ _ _

theorem apply_beta (d : (arg f g Q).Value) :
    ((arg f g Q).app (result f g Q) (lambda f g Q) d).val =
      (arg f g Q).graph d ≫ selectedArg f g Q ≫ (selected_inhabited f g Q).choose := by
  rw [lambda,Context.Family.app_beta]
  rfl

theorem change {C : Cubes.{u+1}} (x : C ⟶ B) :
    ((glueType f g Q).pull x).pack ((body f g Q).pull ((glueType f g Q).lift x))
      (substitute (glueTerm f g Q) x)
      ((glueType f g Q).secondChange (body f g Q) (glueTerm f g Q) (component f g Q) x) =
      (glueType f g Q).sumChange (body f g Q) (term f g Q) x :=
  Context.Family.pack_pull _ _ _ _ _

end SplitRule
end VariableGlue
end HomotopyPushout
end RSTT.Triangulated
