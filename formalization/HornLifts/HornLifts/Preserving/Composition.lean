import HornLifts.Vertical

/-! The comparison of vertical and natural markings preserves enriched composition. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts.Diagrams
open Higher MarkedSSet
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1400
set_option maxHeartbeats 145000

variable {B X Y Z K : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {r : Z ⟶ B}

variable (hp : IsCartesianFibration p) (hq : IsCartesianFibration q) (hr : IsCartesianFibration r)

theorem eval_include (f : K ⟶ Maps hp hq) :
    ev (f ≫ includeMaps hp hq) = ev f := by
  rw [← eval_compare hp hq, includeMaps, Category.assoc, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id, ev_forget]

theorem eval_id (A : MarkedSSetOver B) :
    ev (sharpMapOverId A) = snd _ _ := by
  rw [← sharpMapOverUnitEquiv_id, ev_unit]
  change _ ≫ 𝟙 _ = _
  rw [Category.comp_id]

theorem eval_comp {A D E : MarkedSSetOver B}
    (f : K ⟶ (sharpMapOver A D : SSet.{u})) (g : K ⟶ (sharpMapOver D E : SSet.{u})) :
    ev (lift f g ≫ sharpMapOverComp A D E) = lift (fst K A.left.obj) (ev f) ≫ ev g :=
  congrArg MarkedSSet.Hom.hom (sharpMapOverEquiv_comp_families A D E f g)

theorem include_id :
    sharpMapOverId (natObj hp) ≫ includeMaps hp hp = sharpMapOverId (presentation hp) := by
  apply ev_injective
  rw [eval_include,eval_id,eval_id]
  rfl

theorem include_pair (f : K ⟶ Maps hp hq) (g : K ⟶ Maps hq hr) :
    lift f g ≫ sharpMapOverComp (natObj hp) (natObj hq) (natObj hr) ≫ includeMaps hp hr =
      lift (f ≫ includeMaps hp hq) (g ≫ includeMaps hq hr) ≫
        sharpMapOverComp (presentation hp) (presentation hq) (presentation hr) := by
  apply ev_injective
  rw [← Category.assoc,eval_include,eval_comp,eval_comp,eval_include,eval_include]
  rfl

theorem include_comp :
    sharpMapOverComp (natObj hp) (natObj hq) (natObj hr) ≫ includeMaps hp hr =
      (includeMaps hp hq ⊗ₘ includeMaps hq hr) ≫
        sharpMapOverComp (presentation hp) (presentation hq) (presentation hr) := by
  have e := include_pair hp hq hr (fst (Maps hp hq) (Maps hq hr)) (snd _ _)
  rw [lift_fst_snd,Category.id_comp] at e
  rw [e]
  congr 1

/-- An object list that remembers only the projection and the horn condition. -/
structure Family (B : SSet.{u}) where
  total : SSet.{u}
  π : total ⟶ B
  cart : IsCartesianFibration π

end RSTT.Grothendieck.HornLifts.Diagrams
