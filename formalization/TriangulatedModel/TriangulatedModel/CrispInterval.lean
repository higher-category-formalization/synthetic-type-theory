import TriangulatedModel.CrispCode

/-!
# The ordinary interval function type over a crisp parameter

The restriction along cube extension computes exponentiation by the
interval family in the slice, including the parameter maps of the
function type. This identifies the domain of the chosen counit.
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

namespace Crisp

open MonoidalCategory CartesianMonoidalCategory
variable {K : SSet.{u}}

abbrev axis (K : SSet.{u}) : Fam K := Over.mk (fst (constant.obj K) interval)

theorem axis_fibration : Fibration (axis K).hom := by
  have := Interval.fibrant.{u}
  exact Simplicial.Test.product_fibration _ _

theorem cylinder_square (X : Fam K) :
    IsPullback (fst X.left interval) (X.hom ▷ interval) X.hom (axis K).hom := by
  refine IsPullback.mk' (whiskerRight_fst _ _).symm ?_ ?_
  · intro T f g e w
    refine CartesianMonoidalCategory.hom_ext f g e ?_
    rw [← whiskerRight_snd X.hom,← Category.assoc,w,Category.assoc]
  · intro T a b e
    refine ⟨CartesianMonoidalCategory.lift a (b ≫ snd _ _),lift_fst _ _,?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,whiskerRight_fst,← Category.assoc,lift_fst]
      exact e
    · rw [Category.assoc,whiskerRight_snd,lift_snd]

abbrev tensor : Fam K ⥤ Fam K :=
  Over.post (X := constant.obj K) (tensorRight interval) ⋙
    Over.map (cylinder.counit.app (constant.obj K))

def cylIso (X : Fam K) : tensor.obj X ≅ (Universe.Split.product (axis K)).obj X :=
  Over.isoMk (cylinder_square X).isoPullback (by
    change _ ≫ pullback.snd _ _ ≫ (axis K).hom =
      (X.hom ▷ interval) ≫ cylinder.counit.app (constant.obj K)
    rw [← Category.assoc,IsPullback.isoPullback_hom_snd]
    rfl)

def cylCompare : tensor (K := K) ≅ Universe.Split.product (axis K) :=
  NatIso.ofComponents cylIso (by
    intro X Y f
    apply Over.OverMorphism.ext
    change (f.left ▷ interval) ≫ (cylinder_square Y).isoPullback.hom =
      (cylinder_square X).isoPullback.hom ≫ ((Universe.Split.product (axis K)).map f).left
    apply pullback.hom_ext
    · rw [Category.assoc,IsPullback.isoPullback_hom_fst,whiskerRight_fst,Category.assoc]
      refine Eq.trans ?_ (congrArg ((cylinder_square X).isoPullback.hom ≫ ·)
        (map_first (axis K) f)).symm
      rw [← Category.assoc]
      exact congrArg (· ≫ f.left) (cylinder_square X).isoPullback_hom_fst.symm
    · rw [Category.assoc,IsPullback.isoPullback_hom_snd,Category.assoc]
      refine Eq.trans ?_ (congrArg ((cylinder_square X).isoPullback.hom ≫ ·)
        (map_second (axis K) f)).symm
      refine Eq.trans ?_ (cylinder_square X).isoPullback_hom_snd.symm
      exact ((tensorRight interval).map_comp f.left Y.hom).symm.trans
        (congrArg (tensorRight interval).map (Over.w f)))

def powerAdj : Universe.Split.product (axis K) ⊣ P 1 :=
  (Over.postAdjunctionRight (Y := constant.obj K) cylinder).ofNatIsoLeft cylCompare

def powerIso : P 1 (K := K) ≅ Universe.Split.power (axis K) :=
  powerAdj.rightAdjointUniq (Universe.Split.adj _)

def evaluate (A : Fam K) : Universe.Split.maps (axis K) ((R 1).obj A) ⟶ A :=
  powerIso.inv.app _ ≫ ε 1 A

def axiom8_adjunction : Universe.Split.power (axis K) ⊣ R 1 :=
  (tiny 1).ofNatIsoLeft powerIso

theorem counit (A : Fam K) : axiom8_adjunction.counit.app A = evaluate A := rfl

end Crisp
end RSTT.Triangulated
