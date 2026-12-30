import TriangulatedModel.TripleChange
import TriangulatedModel.TriangleCommon

/-! # Substituting into interpreted dependent triangles and their three restrictions -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace A2.Restriction
open Binder
variable {X Y : Cubes.{u}} (A : Family (first X)) (f : Y ⟶ X)

abbrev reindex := A.pull (step f)

theorem section_pull : sectionType (reindex A f) = (sectionType A).pull f :=
  (step_along f).pi rfl

theorem bottom_pull : atZero (reindex A f) = (atZero A).pull f := by
  apply congrArg (Family.mk A.d)
  change zero Y ≫ step f ≫ A.name = f ≫ zero X ≫ A.name
  rw [← Category.assoc,step_zero,Category.assoc]

theorem result_pull : result (reindex A f) = (result A).pull (triple f) := by
  apply congrArg (Family.mk A.d)
  change anchor Y ≫ step f ≫ A.name = triple f ≫ anchor X ≫ A.name
  rw [← Category.assoc,← triple_anchor,Category.assoc]

theorem inner_pull :
    (positions Y).pi (result (reindex A f)) =
    ((positions X).pi (result A)).pull (square f) :=
  (triple_along f).pi (result_pull A f)

theorem middle_pull :
    (I (first Y)).pi ((positions Y).pi (result (reindex A f))) =
    ((I (first X)).pi ((positions X).pi (result A))).pull (step f) :=
  (step_along (step f)).pi (inner_pull A f)

theorem triangle_pull : triangleType (reindex A f) = (triangleType A).pull f :=
  (step_along f).pi (middle_pull A f)

variable (t : (triangleType A).Value)

def change : (triangleType (reindex A f)).Value :=
  ⟨f ≫ t.val,by
    have h : (triangleType (reindex A f)).name = f ≫ (triangleType A).name :=
      eq_of_heq (Family.mk.inj (triangle_pull A f)).2
    change (f ≫ t.val) ≫ (triangleType A).d.p = _
    rw [Category.assoc,t.2,h]⟩

theorem read_change :
    (read (reindex A f) (change A f t)).val = triple f ≫ (read A t).val := by
  have h : Over t (change A f t) f := rfl
  have h₁ := (step_along f).body (middle_pull A f) h
  have h₂ := (step_along (step f)).body (inner_pull A f) h₁
  have h₃ := (triple_along f).body (result_pull A f) h₂
  exact eq_of_heq (Element.mk.inj h₃).2

theorem sideBody_change :
    sideBody (reindex A f) (change A f t) = substitute (sideBody A t) (step f) := by
  apply Subtype.ext
  dsimp only [sideBody,substitute]
  rw [read_change,← Category.assoc,triple_side,Category.assoc]

theorem diagBody_change :
    diagBody (reindex A f) (change A f t) = substitute (diagBody A t) (step f) := by
  apply Subtype.ext
  dsimp only [diagBody,substitute]
  rw [read_change,← Category.assoc,triple_diag,Category.assoc]

theorem sideSection_change :
    Over (sideSection A t) (sideSection (reindex A f) (change A f t)) f := by
  apply (step_along f).lam (show reindex A f = A.pull (step f) from rfl)
  rw [sideBody_change]
  rfl

theorem diagSection_change :
    Over (diagSection A t) (diagSection (reindex A f) (change A f t)) f := by
  apply (step_along f).lam (show reindex A f = A.pull (step f) from rfl)
  rw [diagBody_change]
  rfl

theorem path_change :
    (path (reindex A f) (change A f t)).val = f ≫ (path A t).val := by
  rw [path_refl,path_refl,start_side,start_side,read_change]
  have e := congrArg (· ≫ (read A t).val) (triple_side f)
  simp only [Category.assoc] at e
  rw [e,← Category.assoc,step_zero]
  simp only [Category.assoc]
  rfl

end A2.Restriction
end RSTT.Triangulated.Context
