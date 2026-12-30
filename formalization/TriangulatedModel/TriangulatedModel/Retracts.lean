import TriangulatedModel.Rebase

/-!
# The injective classifier via retractions

A retraction of the comparison with an injective fibration exhibits
the pulled back display as a retract of a fibration. Conversely, for
each injective display the lifting property supplies such a choice.
The universal choice then lives over the enlarged base of codes.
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

namespace Universe.Split

variable {B : Cubes.{u}} {p q : Over B} (i : p ⟶ q) (x : Over B)

def retractMap (d : x ⟶ object i) : pullback x.hom q.hom ⟶ pullback x.hom p.hom :=
  pullback.lift (first x q) (unpack x i d).left (by
    exact (pullback.condition).trans (Over.w (unpack x i d)).symm)

theorem retractMap_first (d : x ⟶ object i) : retractMap i x d ≫ first x p = first x q :=
  pullback.lift_fst _ _ _

theorem retractMap_second (d : x ⟶ object i) :
    retractMap i x d ≫ second x p = (unpack x i d).left :=
  pullback.lift_snd _ _ _

theorem retractMap_section (d : x ⟶ object i) :
    ((act i).app x).left ≫ retractMap i x d = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.id_comp]
    exact (congrArg (((act i).app x).left ≫ ·) (retractMap_first i x d)).trans (act_first i x)
  · rw [Category.assoc, Category.id_comp]
    exact (congrArg (((act i).app x).left ≫ ·) (retractMap_second i x d)).trans
      (congrArg (fun m => Over.Hom.left m) (section_eq x i d))

theorem fibration [Fibration q.hom] (d : x ⟶ object i) : Fibration (first x p) := by
  let t : RetractArrow (first x p) (first x q) :=
    { i := Arrow.homMk ((act i).app x).left (𝟙 x.left) ((act_first i x).trans (Category.comp_id _).symm)
      r := Arrow.homMk (retractMap i x d) (𝟙 x.left) ((retractMap_first i x d).trans (Category.comp_id _).symm)
      retract := by
        ext : 1
        · exact retractMap_section i x d
        · exact Category.comp_id _ }
  rw [fibration_iff]
  exact (fibrations _).of_retract t ((fibrations _).of_isPullback
    (IsPullback.of_hasPullback _ _).flip (mem_fibrations q.hom))

def ofRetraction (r : pullback x.hom q.hom ⟶ pullback x.hom p.hom)
    (e : ((act i).app x).left ≫ r = 𝟙 _) (w : r ≫ first x p = first x q) :
    x ⟶ object i :=
  pack x i (Over.homMk (r ≫ second x p) (by
    change (r ≫ pullback.snd _ _) ≫ p.hom = pullback.snd _ _ ≫ q.hom
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, w, pullback.condition])) (by
      apply Over.OverMorphism.ext
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ second x p) e).trans (Category.id_comp _)))

theorem ofRetraction_unpack (r : pullback x.hom q.hom ⟶ pullback x.hom p.hom)
    (e : ((act i).app x).left ≫ r = 𝟙 _) (w : r ≫ first x p = first x q) :
    (unpack x i (ofRetraction i x r e w)).left = r ≫ second x p := by
  rw [ofRetraction, unpack_pack]
  rfl

theorem choose [Mono i.left] [WeakEquivalence i.left] (hp : RowFib p.hom)
    (hq : RowFib q.hom) [Fibration (first x p)] : Nonempty (x ⟶ object i) := by
  have : HasLiftingProperty ((act i).app x).left (first x p) :=
    MorphismProperty.hasLiftingProperty_of_wfs _ _ (trivial i x hp hq) (mem_fibrations _)
  let t : CommSq (𝟙 _) ((act i).app x).left (first x p) (first x q) :=
    ⟨(Category.id_comp _).trans (act_first i x).symm⟩
  exact ⟨ofRetraction i x t.lift t.fac_left t.fac_right⟩

end Universe.Split
end RSTT.Triangulated
