import TriangulatedModel.ArrowTerms

/-! # Base change for the split presentation of the arrow universe -/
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

variable (k : Δ ⟶ Γ) (l : Θ ⟶ Δ) (m : Θ ⟶ Γ) (e : m = l ≫ k)

def reindex (e : m = l ≫ k) : (arg x m).total ⟶ (arg x k).total :=
  pullback.lift ((arg x m).projection ≫ l) (arg x m).coord (by
    change (_ ≫ l) ≫ k ≫ x = (arg x m).coord ≫ generic
    rw [Category.assoc,← Category.assoc l,← e]
    exact (arg x m).square.w.symm)

include e

@[reassoc] theorem reindex_fst :
    reindex x k l m e ≫ (arg x k).projection = (arg x m).projection ≫ l :=
  pullback.lift_fst _ _ _

@[reassoc] theorem reindex_snd :
    reindex x k l m e ≫ (arg x k).coord = (arg x m).coord :=
  pullback.lift_snd _ _ _

@[reassoc] theorem reindex_lift :
    reindex x k l m e ≫ (domain x).lift k = (domain x).lift m := by
  apply (domain x).square.hom_ext
  · rw [Category.assoc,Family.lift_coord,Family.lift_coord]
    exact reindex_snd _ _ _ _ _
  · rw [Category.assoc,Family.lift_projection,Family.lift_projection]
    exact (reindex_fst_assoc x k l m e k).trans (congrArg ((arg x m).projection ≫ ·) e.symm)

theorem read_natural (v : ((arr x y).pull k).Value) (w : ((arr x y).pull m).Value)
    (h : w.val = l ≫ v.val) :
    reindex x k l m e ≫ (read x y k v).val = (read x y m w).val := by
  have u : reindex x k l m e ≫ (arg x k).plug (rest x y k) (asFun x y k v) =
      (arg x m).plug (rest x y m) (asFun x y m w) := by
    apply pullback.hom_ext
    · refine Eq.trans ?_ ((arg x m).plug_fst _ (asFun x y m w)).symm
      rw [Category.assoc,Family.plug_fst,reindex_fst_assoc]
      exact congrArg (_ ≫ ·) h.symm
    · refine Eq.trans ?_ ((arg x m).plug_snd _ (asFun x y m w)).symm
      rw [Category.assoc,Family.plug_snd]
      unfold arg rest
      rw [Family.input_pull,Family.input_pull,reindex_lift_assoc]
  dsimp only [read,Family.body]
  rw [← Category.assoc,u]
  rfl

theorem name_natural (v : ((arr x y).pull k).Value) (w : ((arr x y).pull m).Value)
    (h : w.val = l ≫ v.val) :
    l ≫ name x y k v = name x y m w := by
  have a : (l ≫ name x y k v) ≫ Maps.ends = m ≫ prod.lift x y := by
    rw [Category.assoc,name_ends,← Category.assoc,e]
  apply (name_iff x y m w _ a).mpr
  apply Subtype.ext
  refine Eq.trans ?_ (read_natural x y k l m e v w h)
  have b : (read x y k v).val =
      Maps.result (valid x y k (name x y k v) (name_ends x y k v)) := (data x y k v).beta.symm
  rw [b,Maps.result_natural]
  dsimp only [evaluation]
  congr 1
  · exact (reindex_fst_assoc _ _ _ _ _ _).symm
  · exact (reindex_snd x k l m e).symm

end Context.Arrows
end RSTT.Triangulated
