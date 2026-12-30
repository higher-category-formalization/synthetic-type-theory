import TriangulatedModel.TriangleGeometry

/-! # The curried sorting term and its retraction -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace A2
variable (X : Cubes.{u})

def topMap : (triangle X).total ⟶ interval :=
  (triangle X).coord ≫ Display.output axis (slice X).d ≫ Display.coord axis (slice X).d

def bottomMap : (triangle X).total ⟶ interval :=
  (triangle X).coord ≫ Display.result axis (slice X).d ≫
    Display.output axis (triangleCondition X).d ≫ Display.coord axis (triangleCondition X).d

theorem top_forget : forget X ≫ left X = topMap X := by
  apply (cancel_epi (unpack X).inv).mp
  have h : (unpack X).inv ≫ forget X = (triangleCondition X).projection :=
    Iso.inv_hom_id_assoc _ _
  rw [← Category.assoc,h]
  change _ = ((I (first X)).packMap (triangleCondition X) ≫ (I X).packMap (slice X)) ≫
    ((I X).sigma (slice X)).coord ≫ Display.output (I X).d (slice X).d ≫
      Display.coord (I X).d (slice X).d
  rw [Category.assoc,Family.packMap_fst_assoc,Family.input_snd]
  exact ((I (first X)).packMap_proj_assoc (triangleCondition X) (I X).coord).symm

theorem bottom_forget : forget X ≫ right X = bottomMap X := by
  apply (cancel_epi (unpack X).inv).mp
  have h : (unpack X).inv ≫ forget X = (triangleCondition X).projection :=
    Iso.inv_hom_id_assoc _ _
  rw [← Category.assoc,h]
  change _ = ((I (first X)).packMap (triangleCondition X) ≫ (I X).packMap (slice X)) ≫
    ((I X).sigma (slice X)).coord ≫ Display.result (I X).d (slice X).d ≫
    Display.output (I (first X)).d (triangleCondition X).d ≫
      Display.coord (I (first X)).d (triangleCondition X).d
  rw [Category.assoc,Family.packMap_snd_assoc]
  change _ = (I (first X)).packMap (triangleCondition X) ≫
    ((I (first X)).sigma (triangleCondition X)).coord ≫ _ ≫ _
  rw [Family.packMap_fst_assoc,Family.input_snd]

abbrev result := (triangle X).pull (base X)
abbrev sortingType := (I X).pi ((I (first X)).pi (result X))
def sorted : (result X).Value := ⟨sort X ≫ (triangle X).coord,by
  change (_ ≫ _) ≫ (triangle X).d.p = base X ≫ (triangle X).name
  rw [Category.assoc,(triangle X).square.w,sort_base_assoc]⟩

def ordering : (sortingType X).Value :=
  (I X).lam _ ((I (first X)).lam _ (sorted X))

def body : (result X).Value :=
  (I (first X)).body _ ((I X).body _ (ordering X))

theorem ordering_beta : body X = sorted X := by
  rw [body,ordering,Family.beta,Family.beta]

def interpreted : second X ⟶ (triangle X).total :=
  (triangle X).pair (base X) (body X)

theorem interpreted_sort : interpreted X = sort X := by
  apply (triangle X).square.hom_ext
  · rw [interpreted,Family.pair_coord,ordering_beta]
    rfl
  · rw [interpreted,Family.pair_projection,sort_base]

@[reassoc] theorem higher : interpreted X ≫ topMap X = join (left X) (right X) := by
  rw [interpreted_sort,← top_forget,← Category.assoc,sort_forget,sortPoint,point_left]

@[reassoc] theorem lower : interpreted X ≫ bottomMap X = meet (left X) (right X) := by
  rw [interpreted_sort,← bottom_forget,← Category.assoc,sort_forget,sortPoint,point_right]

theorem retract : forget X ≫ interpreted X = 𝟙 _ := by rw [interpreted_sort,sort_retract]

def sortAt : (triangle X).again.Value :=
  ⟨forget X ≫ (body X).val,by
    have h : (body X).val ≫ (triangle X).d.p = base X ≫ (triangle X).name := (body X).2
    change (_ ≫ _) ≫ (triangle X).d.p = (triangle X).projection ≫ (triangle X).name
    rw [Category.assoc,h,← Category.assoc,forget_base]⟩

theorem compute : sortAt X = (triangle X).var := by
  apply Subtype.ext
  have h : interpreted X ≫ (triangle X).coord = (body X).val := Family.pair_coord _ _ _
  change forget X ≫ (body X).val = (triangle X).coord
  rw [← h,← Category.assoc,retract,Category.id_comp]

abbrev motive := (triangle X).again.identity (triangle X).var (sortAt X)
def sortPath : (motive X).Value := by
  rw [motive,compute]
  exact (triangle X).again.refl _

def retraction : ((triangle X).pi (motive X)).Value :=
  (triangle X).lam (motive X) (sortPath X)

theorem retraction_beta : (triangle X).body (motive X) (retraction X) = sortPath X :=
  Family.beta _ _ _

end A2
end RSTT.Triangulated.Context
