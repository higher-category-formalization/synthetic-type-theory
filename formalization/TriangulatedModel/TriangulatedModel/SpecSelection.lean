import TriangulatedModel.SpecProduct

/-!
# Selecting the representing candidate

The projection of the choice over the first variable is the identity.
The second variable is the small code of the representing family.
Its pullback computes the domain of the candidate map, so the transpose
of the chosen counit is an isomorphism there.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 125000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory

namespace Crisp.Spec.Selection
open Generic
variable (n : ℕ)

abbrev X := (R n).obj input.{u}
abbrev code := (R_code n input.{u} input_code).choose
abbrev tag := (R_code n input.{u} input_code).choose_spec.choose

theorem selected : IsPullback (tag.{u} n) (X n).hom Universe.generic (code n) :=
  (R_code n input input_code).choose_spec.choose_spec

def pick : names.{u} ⟶ pairs.{u} := prod.lift (𝟙 _) (point.map (X := constant.obj names.{u}) (code.{u} n))

theorem fst : pick.{u} n ≫ first = 𝟙 _ := prod.lift_fst _ _

theorem snd : constant.map (pick.{u} n) ≫ constant.map second ≫ principal = code n := by
  have h : RSTT.Triangulated.counit.app (constant.obj names.{u}) = 𝟙 _ := by
    ext Q : 2
    exact Category.id_comp _
  have w := RSTT.Triangulated.counit.naturality (code.{u} n)
  rw [h,Category.id_comp] at w
  rw [← Category.assoc,← Functor.map_comp,pick,second,prod.lift_snd]
  exact w

def value : (X.{u} n).left ⟶ D.left :=
  second_variable.lift (tag n) ((X n).hom ≫ constant.map (pick n))
    ((selected n).w.trans (by rw [Category.assoc,snd]))

theorem value_square : IsPullback (value.{u} n) (X n).hom D.hom (constant.map (pick n)) := by
  refine IsPullback.of_right ?_ (second_variable.lift_snd _ _ _) second_variable
  have e : value.{u} n ≫ project second ≫ pullback.snd principal.{u} Universe.generic =
      tag n := second_variable.lift_fst _ _ _
  rw [e,snd]
  exact selected n

abbrev context := base.obj (Over.mk (pick.{u} n))
abbrev parameter := Universe.Split.first (context.{u} n) D

def identify : ((Universe.Split.product D).obj (context.{u} n)).left ≅ (X n).left :=
  (value_square.{u} n).flip.isoPullback.symm

theorem identify_over :
    (identify.{u} n).hom ≫ (X n).hom = parameter n :=
  (value_square.{u} n).flip.isoPullback_inv_fst

theorem pointwise :
    (identify.{u} n).hom ≫ (X n).hom =
      (parameter n ≫ constant.map (pick n)) ≫ constant.map first := by
  rw [identify_over,Category.assoc,← Functor.map_comp,fst]
  exact (Category.comp_id (parameter n)).symm

def map : Lift n D.{u} A (pick n) :=
  Over.homMk ((pulled n).lift (identify n).hom (parameter n ≫ constant.map (pick n))
    (pointwise n)) ((pulled n).lift_snd _ _ _ |>.trans (Over.w (Universe.Split.fst D (context n))))

theorem evaluates : (map.{u} n).left ≫ liftR n = (identify n).hom :=
  (pulled n).lift_fst _ _ _

theorem good : Good (A := D) (map.{u} n) := by
  refine IsPullback.of_right ?_ ?_ (pulled n)
  · change IsPullback (_ ≫ liftR n) (parameter n) _ (constant.map (pick n) ≫ constant.map first)
    rw [evaluates,← Functor.map_comp,fst]
    change IsPullback _ _ _ (𝟙 (constant.obj names.{u}))
    exact IsPullback.of_horiz_isIso ⟨(identify_over n).trans (Category.comp_id _).symm⟩
  · exact (pulled n).lift_snd _ _ _

abbrev selectedPoint := (Spec.choose n D.{u} A (map n)).left

theorem point_over : selectedPoint.{u} n ≫ (candidates n D A).hom = pick n := Over.w _

theorem point_first : selectedPoint.{u} n ≫ (candidates n D A).hom ≫ first = 𝟙 _ := by
  rw [← Category.assoc,point_over,fst]
  rfl

end Crisp.Spec.Selection
end RSTT.Triangulated
