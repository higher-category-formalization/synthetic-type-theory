import TriangulatedModel.BinaryApplied

/-! # The two projected injections as ordinary functions of decoded names -/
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


namespace HomotopyPushout
open Universe Universe.Split
variable {Γ Δ : Cubes.{u+1}}

namespace Binary
open Section

namespace Universal
open Context


abbrev outName := target.{u}.d.name bounded
abbrev resultType := decode (code outName.{u})
abbrev tag := target.{u}.d.tag bounded

def presentOut : Presents resultType.{u} Z :=
  ⟨tag,target.d.names bounded⟩

def leftMap : (Context.arrow (decode (code fst.{u})) resultType).Value :=
  presentX.term presentOut (Binary.inl X Y Q)
def rightMap : (Context.arrow (decode (code snd.{u})) resultType).Value :=
  presentY.term presentOut (Binary.inr X Y Q)

theorem compute_left :
    presentX.{u}.toTotal.hom ≫ ((decode (code fst)).body _ leftMap).val =
      (Binary.inl X Y Q).left ≫ tag :=
  Presents.term_beta _ _ _

theorem compute_right :
    presentY.{u}.toTotal.hom ≫ ((decode (code snd)).body _ rightMap).val =
      (Binary.inr X Y Q).left ≫ tag :=
  Presents.term_beta _ _ _

variable (a b : (universeType Γ).Value)

def leftArrow : (Context.arrow (decode a) (decode (sum a b))).Value :=
  ⟨name a b ≫ leftMap.val,by
    change (_ ≫ _) ≫ (Context.arrow (decode (code fst)) resultType).d.p = _
    rw [Category.assoc,leftMap.2]
    exact (Context.Arrow.change (decode (code fst)) resultType (name a b) a.val
      (name a b ≫ outName) (Limits.prod.lift_fst a.val b.val).symm rfl).symm⟩

def rightArrow : (Context.arrow (decode b) (decode (sum a b))).Value :=
  ⟨name a b ≫ rightMap.val,by
    change (_ ≫ _) ≫ (Context.arrow (decode (code snd)) resultType).d.p = _
    rw [Category.assoc,rightMap.2]
    exact (Context.Arrow.change (decode (code snd)) resultType (name a b) b.val
      (name a b ≫ outName) (Limits.prod.lift_snd a.val b.val).symm rfl).symm⟩

theorem read_left :
    Binary.eval (Over.homMk (leftTerm a b).val (leftTerm a b).2 :
      Over.mk (name a b) ⟶ maps X Z) = second (Over.mk (name a b)) X ≫ (Binary.inl X Y Q).left := by
  let k : Over.mk (name a b) ⟶ Over.mk (𝟙 _) := Over.homMk (name a b) (Category.comp_id _)
  have e : (Over.homMk (leftTerm a b).val (leftTerm a b).2 :
      Over.mk (name a b) ⟶ maps X Z) = k ≫ quoted (Binary.inl X Y Q) (Over.mk (𝟙 _)) :=
    Over.OverMorphism.ext (left_value a b)
  rw [e,quoted_change,eval_quoted]

theorem read_code : (rightTerm a b).val ≫ (maps Y Z).hom = name a b := by
  calc
    _ = (name a b ≫ (Rule.rTerm X Y Q).val) ≫ _ := congrArg (· ≫ (maps Y Z).hom) (right_value a b)
    _ = name a b := by
      change (name a b ≫ (quoted (Binary.inr X Y Q) (Over.mk (𝟙 _))).left) ≫ _ = _
      rw [Category.assoc,Over.w]
      exact Category.comp_id _

theorem read_right :
    Binary.eval (Over.homMk (rightTerm a b).val (read_code a b) :
      Over.mk (name a b) ⟶ maps Y Z) = second (Over.mk (name a b)) Y ≫ (Binary.inr X Y Q).left := by
  let k : Over.mk (name a b) ⟶ Over.mk (𝟙 _) := Over.homMk (name a b) (Category.comp_id _)
  have e : (Over.homMk (rightTerm a b).val (read_code a b) :
      Over.mk (name a b) ⟶ maps Y Z) = k ≫ quoted (Binary.inr X Y Q) (Over.mk (𝟙 _)) :=
    Over.OverMorphism.ext (right_value a b)
  rw [e,quoted_change,eval_quoted]

theorem left_change (k : Δ ⟶ Γ) :
    (leftArrow (Context.change a k) (Context.change b k)).val = k ≫ (leftArrow a b).val :=
  (congrArg (· ≫ leftMap.val) (name_change a b k)).trans (Category.assoc _ _ _)

theorem right_change (k : Δ ⟶ Γ) :
    (rightArrow (Context.change a k) (Context.change b k)).val = k ≫ (rightArrow a b).val :=
  (congrArg (· ≫ rightMap.val) (name_change a b k)).trans (Category.assoc _ _ _)

end Universal
end Binary
end HomotopyPushout
end RSTT.Triangulated
