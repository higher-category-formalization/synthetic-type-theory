module

public import HigherToposTheory.Chapter3.SharpMappingBaseRestriction
public import HigherToposTheory.Chapter3.SharpSliceEnrichment
import all HigherToposTheory.Chapter3.SharpSliceEnrichment

/-! # Pullback in the sharp enrichment -/

public section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  SSet HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Straightening.SharpPullback

set_option backward.isDefEq.respectTransparency false

variable {S T : SSet.{u}} (t : T ⟶ S)
  (X Y Z : MarkedSSetOver S)

abbrev obj := (Over.pullback (sharp.map t)).obj X
abbrev first : (obj t X).left ⟶ X.left := pullback.fst X.hom (sharp.map t)

theorem square : IsPullback (first t X) (obj t X).hom X.hom (sharp.map t) :=
  IsPullback.of_hasPullback _ _

def map : (sharpMapOver X Y : SSet.{u}) ⟶ (sharpMapOver (obj t X) (obj t Y) : SSet.{u}) :=
  sharpMapOverRestriction (square t X) (square t Y)

theorem family {K : SSet.{u}} (a : K ⟶ (sharpMapOver X Y : SSet.{u})) :
    (sharpMapOverEquiv K (obj t X) (obj t Y) (a ≫ map t X Y)).1 ≫ first t Y =
      sharp.obj K ◁ first t X ≫ (sharpMapOverEquiv K X Y a).1 :=
  sharpMapOverRestriction_fst (square t X) (square t Y) a

private theorem identity_family {S : SSet.{u}} (A : MarkedSSetOver S) :
    (sharpMapOverEquiv _ A A (sharpMapOverId A)).1 =
      snd (sharp.obj (𝟙_ SSet.{u})) A.left := by
  change (β_ _ _).hom ≫ markedFamily A A (coreTranspose (sharpMapOverId A)) = _
  rw [coreTranspose_sharpId, markedFamily_constant, Over.id_left, Category.comp_id, braiding_hom_fst]

theorem map_id :
    sharpMapOverId X ≫ map t X X = sharpMapOverId (obj t X) := by
  apply (sharpMapOverEquiv _ (obj t X) (obj t X)).injective
  apply Subtype.ext
  apply (square t X).hom_ext
  · rw [family, identity_family, identity_family, whiskerLeft_snd]
  · exact (sharpMapOverEquiv _ _ _ _).2.trans (sharpMapOverEquiv _ _ _ _).2.symm

theorem comp_families {K : SSet.{u}} (a : K ⟶ (sharpMapOver X Y : SSet.{u}))
    (b : K ⟶ (sharpMapOver Y Z : SSet.{u})) :
    (lift a b ≫ sharpMapOverComp X Y Z) ≫ map t X Z =
      lift (a ≫ map t X Y) (b ≫ map t Y Z) ≫
        sharpMapOverComp (obj t X) (obj t Y) (obj t Z) := by
  apply (sharpMapOverEquiv _ (obj t X) (obj t Z)).injective
  apply Subtype.ext
  apply (square t Z).hom_ext
  · rw [family, sharpMapOverEquiv_comp_families, sharpMapOverEquiv_comp_families,
      Category.assoc, family, ← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, whiskerLeft_fst]
    · simp only [Category.assoc, lift_snd, whiskerLeft_snd, lift_snd_assoc]
      exact (family t X Y a).symm
  · exact (sharpMapOverEquiv _ _ _ _).2.trans (sharpMapOverEquiv _ _ _ _).2.symm

theorem map_comp :
    sharpMapOverComp X Y Z ≫ map t X Z =
      (map t X Y ⊗ₘ map t Y Z) ≫ sharpMapOverComp (obj t X) (obj t Y) (obj t Z) := by
  have h := comp_families t X Y Z (fst _ _) (snd _ _)
  rw [lift_fst_snd, Category.id_comp] at h
  refine h.trans (congrArg (· ≫ _) ?_)
  apply CartesianMonoidalCategory.hom_ext <;> simp

-- Rewrite the entire unit and composition functions before specializing.
private theorem id_eq : eId SSet.{u} (C := MarkedSSetOver S) = sharpMapOverId := by rfl

private theorem comp_eq : eComp SSet.{u} (C := MarkedSSetOver S) = sharpMapOverComp := by rfl

@[expose] def allObjects : EnrichedFunctor SSet.{u} (MarkedSSetOver S) (MarkedSSetOver T) where
  obj := obj t
  map := map t
  map_id X := by
    rw [id_eq, id_eq]
    exact map_id t X
  map_comp X Y Z := by
    rw [comp_eq, comp_eq]
    exact map_comp t X Y Z

theorem allObjects_obj : (allObjects t).obj X = obj t X := by rfl

theorem allObjects_map : (allObjects t).map X Y = map t X Y := by rfl

end RSTT.Grothendieck.Straightening.SharpPullback
