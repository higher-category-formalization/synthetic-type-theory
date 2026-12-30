import TriangulatedModel.BinderChange
import TriangulatedModel.TriangleRestriction

/-! # Change of context for the interval, the square and the ordered triple -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace Binder
variable {X Y : Cubes.{u}} {A : Family X} {A' : Family Y} {f : Y ⟶ X}

def lift (e : A' = A.pull f) : A'.total ⟶ A.total := model.lift A f A' e

theorem lifted (e : A' = A.pull f) : Along A A' f (lift e) := by
  subst A'
  exact ⟨rfl,A.lift_projection f,congrArg (Element.mk A.d) (A.lift_coord f).symm⟩
end Binder

namespace A2.Restriction
open Binder
variable {X Y : Cubes.{u}} (f : Y ⟶ X)

theorem axis_pull : I Y = (I X).pull f :=
  congrArg (Family.mk axis) (terminalIsTerminal.hom_ext _ _)

abbrev step := Binder.lift (axis_pull f)
abbrev square := step (step f)

theorem step_along : Along (I X) (I Y) f (step f) := lifted _

@[reassoc] theorem step_proj :
    step f ≫ (I X).projection = (I Y).projection ≫ f := (step_along f).base

@[reassoc] theorem step_coord : step f ≫ topVar X = topVar Y :=
  (eq_of_heq (Element.mk.inj (step_along f).term).2).symm

@[reassoc] theorem step_zero :
    zero Y ≫ step f = f ≫ zero X := by
  apply (I X).square.hom_ext
  · have w : step f ≫ (I X).coord = (I Y).coord := step_coord f
    rw [Category.assoc,w,zero,Family.graph_coord,Category.assoc,zero,Family.graph_coord]
    rfl
  · rw [Category.assoc,step_proj,zero,Family.graph_projection_assoc,Category.assoc,zero,
      Family.graph_projection,Category.comp_id]

@[reassoc] theorem square_left : square f ≫ left X = left Y := by
  rw [square,left,step_proj_assoc,step_coord]

@[reassoc] theorem square_right : square f ≫ right X = right Y := step_coord _

theorem condition_pull : positions Y = (positions X).pull (square f) := by
  change Le (right Y) (left Y) = (Le (right X) (left X)).pull _
  rw [← le_pull,square_right,square_left]

abbrev triple := Binder.lift (condition_pull f)

theorem triple_along : Along (positions X) (positions Y) (square f) (triple f) := lifted _

@[reassoc] theorem triple_proj : triple f ≫ dropProof X = dropProof Y ≫ square f :=
  (triple_along f).base

@[reassoc] theorem triple_anchor : triple f ≫ anchor X = anchor Y ≫ step f := by
  rw [anchor,triple_proj_assoc,square,step_proj,anchor,Category.assoc]

theorem triple_side : side Y ≫ triple f = step f ≫ side X := by
  have := proof_mono X
  apply (cancel_mono (dropProof X)).mp
  rw [Category.assoc,Category.assoc,triple_proj,← Category.assoc]
  rw [side_drop,side_drop]
  exact step_zero (step f)

theorem triple_diag : diag Y ≫ triple f = step f ≫ diag X := by
  have := proof_mono X
  apply (cancel_mono (dropProof X)).mp
  rw [Category.assoc,Category.assoc,triple_proj,← Category.assoc]
  rw [diag,diag,tuple_drop,tuple_drop]
  apply square_ext
  · rw [Category.assoc,Category.assoc,square,base,step_proj_assoc,step_proj]
    change point _ _ _ ≫ base Y ≫ f = step f ≫ point _ _ _ ≫ base X
    rw [point_base_assoc,point_base,step_proj]
  · rw [Category.assoc,Category.assoc,square_left,
      point_left,point_left,step_coord]
  · rw [Category.assoc,Category.assoc,square_right,
      point_right,point_right,step_coord]

end A2.Restriction
end RSTT.Triangulated.Context
