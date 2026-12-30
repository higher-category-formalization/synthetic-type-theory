import TriangulatedModel.RestrictionSubstitution

/-! # Boundary restriction as one term of a function type -/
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
variable {X Y Z : Cubes.{u}}

@[reassoc] theorem step_comp (f : Y ⟶ X) (g : Z ⟶ Y) :
    step g ≫ step f = step (g ≫ f) := by
  apply (I X).square.hom_ext
  · change (_ ≫ _) ≫ topVar X = _ ≫ topVar X
    rw [Category.assoc,step_coord,step_coord,step_coord]
  · rw [Category.assoc,step_proj,step_proj_assoc,step_proj]

theorem step_id (X : Cubes.{u}) : step (𝟙 X) = 𝟙 _ := by
  apply (I X).square.hom_ext
  · change _ ≫ topVar X = _ ≫ topVar X
    rw [step_coord,Category.id_comp]
  · rw [step_proj,Category.comp_id,Category.id_comp]

variable (A : Family (first X))

theorem reindex_comp (f : Y ⟶ X) (g : Z ⟶ Y) :
    reindex (reindex A f) g = reindex A (g ≫ f) :=
  congrArg (Family.mk A.d) (step_comp_assoc f g A.name)

theorem reindex_id : reindex A (𝟙 _) = A := by
  apply congrArg (Family.mk A.d)
  change step (𝟙 X) ≫ A.name = A.name
  rw [step_id,Category.id_comp]

abbrev overTriangle := reindex A (triangleType A).projection

def argument : (triangleType (overTriangle A)).Value :=
  ⟨(triangleType A).coord,by
    have h : (triangleType (overTriangle A)).name =
        (triangleType A).projection ≫ (triangleType A).name :=
      eq_of_heq (Family.mk.inj (triangle_pull A (triangleType A).projection)).2
    exact (triangleType A).square.w.trans h.symm⟩

abbrev output := (boundary A).pull (triangleType A).projection
abbrev type := (triangleType A).pi (output A)

def expression : (output A).Value :=
  ⟨(toBoundary (overTriangle A) (argument A)).val,by
    have h : (boundary (overTriangle A)).name = (output A).name :=
      eq_of_heq (Family.mk.inj (boundary_pull A (triangleType A).projection)).2
    exact (toBoundary (overTriangle A) (argument A)).2.trans h⟩

def restriction : (type A).Value := (triangleType A).lam _ (expression A)

theorem specialize (t : (triangleType A).Value) :
    reindex (overTriangle A) ((triangleType A).graph t) = A := by
  rw [overTriangle,reindex_comp,Family.graph_projection,reindex_id]

theorem beta (t : (triangleType A).Value) :
    ((triangleType A).app _ (restriction A) t).val = (toBoundary A t).val := by
  rw [restriction,Family.app_beta]
  have h : Over (argument A) t ((triangleType A).graph t) :=
    congrArg (Element.mk (triangleType A).d) ((triangleType A).graph_coord t).symm
  have j := natural (overTriangle A) ((triangleType A).graph t) (argument A)
    (specialize A t).symm h
  exact (eq_of_heq (Element.mk.inj j).2).symm

variable (f : Y ⟶ X)
abbrev atTriangle := Binder.lift (triangle_pull A f)

theorem overTriangle_pull :
    overTriangle (reindex A f) = reindex (overTriangle A) (atTriangle A f) := by
  have h : atTriangle A f ≫ (triangleType A).projection =
      (triangleType (reindex A f)).projection ≫ f := (lifted (triangle_pull A f)).base
  rw [overTriangle,overTriangle,reindex_comp,reindex_comp,h]

theorem argument_pull :
    Over (argument A) (argument (reindex A f)) (atTriangle A f) :=
  (lifted (triangle_pull A f)).term

theorem output_pull :
    output (reindex A f) = (output A).pull (atTriangle A f) := by
  have h : atTriangle A f ≫ (triangleType A).projection =
      (triangleType (reindex A f)).projection ≫ f := (lifted (triangle_pull A f)).base
  rw [output,output,boundary_pull]
  apply congrArg (Family.mk (boundary A).d)
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (boundary A).name) h.symm)).trans
    (Category.assoc _ _ _)

theorem expression_pull :
    Over (expression A) (expression (reindex A f)) (atTriangle A f) :=
  natural (overTriangle A) (atTriangle A f) (argument A)
    (overTriangle_pull A f) (argument_pull A f)

theorem type_pull : type (reindex A f) = (type A).pull f :=
  (lifted (triangle_pull A f)).pi (output_pull A f)

theorem restriction_pull :
    Over (restriction A) (restriction (reindex A f)) f :=
  (lifted (triangle_pull A f)).lam (output_pull A f) (expression_pull A f)

end A2.Restriction
end RSTT.Triangulated.Context
