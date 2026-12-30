import TriangulatedModel.ArrowChange

/-! # The comparison of function contexts is cartesian -/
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


namespace Context.Arrows
open Universe
variable {Γ Δ Θ : Cubes.{u+1}} (x y : Γ ⟶ U.{u})

def arrow : (arr x y).total ⟶ Maps.base :=
  name x y (arr x y).projection (arr x y).var

@[reassoc] theorem arrow_ends :
    arrow x y ≫ Maps.ends = (arr x y).projection ≫ prod.lift x y :=
  name_ends _ _ _ _

@[reassoc] theorem source : arrow x y ≫ Maps.src = (arr x y).projection ≫ x := by
  rw [Maps.src,arrow_ends_assoc]
  exact congrArg (_ ≫ ·) (prod.lift_fst x y)

@[reassoc] theorem target : arrow x y ≫ Maps.tgt = (arr x y).projection ≫ y := by
  rw [Maps.tgt,arrow_ends_assoc]
  exact congrArg (_ ≫ ·) (prod.lift_snd x y)

def point (l : Δ ⟶ (arr x y).total) (k : Δ ⟶ Γ)
    (e : k = l ≫ (arr x y).projection) : ((arr x y).pull k).Value :=
  ⟨l ≫ (arr x y).coord,by
    change (_ ≫ _) ≫ (arr x y).d.p = k ≫ (arr x y).name
    rw [Category.assoc,(arr x y).square.w,← Category.assoc,e]⟩

theorem named (l : Δ ⟶ (arr x y).total) (k : Δ ⟶ Γ)
    (e : k = l ≫ (arr x y).projection) :
    l ≫ arrow x y = name x y k (point x y l k e) :=
  name_natural x y _ l k e (arr x y).var _ rfl

theorem cartesian : IsPullback (arrow x y) (arr x y).projection Maps.ends (prod.lift x y) := by
  refine IsPullback.mk' (arrow_ends x y) ?_ ?_
  · intro Δ f g he hp
    let k := f ≫ (arr x y).projection
    have a : point x y f k rfl = point x y g k hp := by
      apply (terms x y k).injective
      exact Subtype.ext ((named x y f k rfl).symm.trans (he.trans (named x y g k hp)))
    exact (arr x y).square.hom_ext (congrArg Subtype.val a) hp
  · intro Δ z k hz
    let w := (terms x y k).symm ⟨z,hz⟩
    refine ⟨(arr x y).pair k w,?_,(arr x y).pair_projection k w⟩
    refine Eq.trans (name_natural x y _ _ _ ((arr x y).pair_projection k w).symm
      (arr x y).var w ((arr x y).pair_coord k w).symm) ?_
    exact congrArg Subtype.val ((terms x y k).apply_symm_apply ⟨z,hz⟩)

end Context.Arrows
end RSTT.Triangulated
