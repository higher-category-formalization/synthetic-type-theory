import TriangulatedModel.BasedStability
import TriangulatedModel.IsEquiv

/-! # The telescope of a variable and a based path out of it -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace Family
open Contracts

variable {Γ Δ : Cubes.{u}} (A : Family Γ)
abbrev pathTel := A.again.dependent A.var
def initial : A.pathTel.total ⟶ A.total := A.again.drop A.var
abbrev middle : A.pathTel.total ⟶ Identity.Path A.d.p := A.pathTel.coord
abbrev reflTel : A.total ⟶ A.pathTel.total := A.again.atRefl A.var

theorem tel_square : IsPullback A.middle A.initial (src A.d.p) A.coord :=
  A.again.dep_square A.var

@[reassoc] theorem tel_left : A.middle ≫ src A.d.p = A.initial ≫ A.coord := A.tel_square.w

@[reassoc] theorem refl_middle : A.reflTel ≫ A.middle = A.coord ≫ Identity.refl A.d.p :=
  A.again.double_coord A.var _ _

@[reassoc] theorem refl_initial : A.reflTel ≫ A.initial = 𝟙 _ :=
  A.again.double_drop A.var _ _

theorem tel_right_base :
    (A.middle ≫ tgt A.d.p) ≫ A.d.p = (A.initial ≫ A.projection) ≫ A.name := by
  rw [Category.assoc,← src_base,← Category.assoc,tel_left,Category.assoc,A.square.w,
    Category.assoc]

def finalPt : A.pathTel.total ⟶ A.total := A.square.lift _ _ A.tel_right_base

@[reassoc] theorem finalPt_coord :
    A.finalPt ≫ A.coord = A.middle ≫ tgt A.d.p := A.square.lift_fst _ _ _

@[reassoc] theorem finalPt_proj :
    A.finalPt ≫ A.projection = A.initial ≫ A.projection := A.square.lift_snd _ _ _

@[reassoc] theorem refl_final : A.reflTel ≫ A.finalPt = 𝟙 _ := by
  apply A.square.hom_ext
  · have e : Identity.refl A.d.p ≫ tgt A.d.p = 𝟙 _ := by
      rw [tgt,← Category.assoc,Identity.refl_over]
      exact pullback.lift_snd _ _ _
    rw [Category.assoc,finalPt_coord,← Category.assoc,refl_middle,Category.assoc,e,
      Category.comp_id,Category.id_comp]
  · rw [Category.assoc,finalPt_proj,refl_initial_assoc,Category.id_comp]

variable (a b : Δ ⟶ A.total) (p : Δ ⟶ Identity.Path A.d.p)
    (h : p ≫ src A.d.p = a ≫ A.coord)

def pathTuple (e : p ≫ src A.d.p = a ≫ A.coord) := A.tel_square.lift p a e

@[reassoc] theorem tuple_path : A.pathTuple a p h ≫ A.middle = p :=
  A.tel_square.lift_fst _ _ _

@[reassoc] theorem tuple_first : A.pathTuple a p h ≫ A.initial = a :=
  A.tel_square.lift_snd _ _ _

theorem tuple_final (hs : p ≫ src A.d.p = a ≫ A.coord)
    (ht : p ≫ tgt A.d.p = b ≫ A.coord) (w : a ≫ A.projection = b ≫ A.projection) :
    A.pathTuple a p hs ≫ A.finalPt = b := by
  apply A.square.hom_ext
  · rw [Category.assoc,finalPt_coord,tuple_path_assoc,ht]
  · rw [Category.assoc,finalPt_proj,tuple_first_assoc,w]

end Family
end RSTT.Triangulated.Context
