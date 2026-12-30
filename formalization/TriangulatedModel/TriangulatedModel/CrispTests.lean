import TriangulatedModel.CrispGeneric

/-!
# Vertical mapping spaces from a represented shape in a flat context

The entire simplicial set of relative maps from a represented shape
is the corresponding value of the display over K. This is an
isomorphism in the slice over K, natural in all displays.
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

namespace Crisp.Tests
open Universe.Split
variable {K : SSet.{u}}

open MonoidalCategory CartesianMonoidalCategory
variable (Q : Shape)

abbrev shape (Q : Shape) (K : SSet.{u}) : Fam K :=
  Over.mk (CartesianMonoidalCategory.snd (represent Q) (constant.obj K))

abbrev test (Q : Shape) (A : Fam K) := maps (shape Q K) A

abbrev evaluate : Fam K ⥤ Over K :=
  Over.post (X := constant.obj K) ((evaluation _ _).obj (op Q))

abbrev param : Over K ⥤ Fam K :=
  Over.post (X := K) (parameter (represent Q)) ⋙
    Over.map ((Represent.adjunction Q).counit.app (constant.obj K))

theorem shape_square (X : Over K) :
    IsPullback (CartesianMonoidalCategory.snd (represent Q) (constant.obj X.left))
      (represent Q ◁ constant.map X.hom) (constant.map X.hom) (shape Q K).hom := by
  refine IsPullback.mk' (whiskerLeft_snd _ _).symm ?_ ?_
  · intro T f g e w
    refine CartesianMonoidalCategory.hom_ext f g ?_ e
    rw [← whiskerLeft_fst (represent Q) (constant.map X.hom),← Category.assoc,w,Category.assoc]
  · intro T a b e
    refine ⟨CartesianMonoidalCategory.lift (b ≫ CartesianMonoidalCategory.fst _ _) a,lift_snd _ _,?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,whiskerLeft_fst,lift_fst]
    · rw [Category.assoc,whiskerLeft_snd,← Category.assoc,lift_snd]
      exact e

def paramIso (X : Over K) :
    (param Q).obj X ≅ (product (shape Q K)).obj (base.obj X) :=
  Over.isoMk (shape_square Q X).isoPullback (by
    change _ ≫ pullback.snd (constant.map X.hom) _ ≫ (shape Q K).hom =
      (represent Q ◁ constant.map X.hom) ≫ (Represent.adjunction Q).counit.app (constant.obj K)
    rw [← Category.assoc,IsPullback.isoPullback_hom_snd]
    rfl)

def paramCompare :
    param Q (K := K) ≅ base ⋙ product (shape Q K) :=
  NatIso.ofComponents (paramIso Q) (by
    intro X Y f
    apply Over.OverMorphism.ext
    change (represent Q ◁ constant.map f.left) ≫ (shape_square Q Y).isoPullback.hom =
      (shape_square Q X).isoPullback.hom ≫ ((product (shape Q K)).map (base.map f)).left
    apply pullback.hom_ext
    · rw [Category.assoc,IsPullback.isoPullback_hom_fst,whiskerLeft_snd,Category.assoc]
      refine Eq.trans ?_ (congrArg ((shape_square Q X).isoPullback.hom ≫ ·)
        (map_first (shape Q K) (base.map f))).symm
      rw [← Category.assoc]
      exact congrArg (· ≫ constant.map f.left) (shape_square Q X).isoPullback_hom_fst.symm
    · rw [Category.assoc,IsPullback.isoPullback_hom_snd,Category.assoc]
      refine Eq.trans ?_ (congrArg ((shape_square Q X).isoPullback.hom ≫ ·)
        (map_second (shape Q K) (base.map f))).symm
      refine Eq.trans ?_ (shape_square Q X).isoPullback_hom_snd.symm
      exact ((parameter (represent Q)).map_comp f.left Y.hom).symm.trans
        (congrArg (parameter (represent Q)).map (Over.w f)))

def relative : base ⋙ product (shape Q K) ⊣ evaluate Q :=
  (Over.postAdjunctionRight (Y := constant.obj K) (Represent.adjunction Q)).ofNatIsoLeft
    (paramCompare Q)

def comparison :
    vertical (shape Q K) ≅ evaluate Q :=
  (parameters _).rightAdjointUniq (relative Q)

variable {A B : Fam K} (f : A ⟶ B)

abbrev post : test Q A ⟶ test Q B := (Universe.Split.power (shape Q K)).map f

theorem detects :
    WeakEquivalence (point.map (post Q f).left) ↔ WeakEquivalence (f.left.app (op Q)) := by
  let i := comparison Q (K := K)
  let w := congrArg (fun x => Over.Hom.left x) (i.hom.naturality f)
  change WeakEquivalence ((vertical (shape Q K)).map f).left ↔ WeakEquivalence ((evaluate Q).map f).left
  have : IsIso (i.hom.app A).left := (Over.forget K).map_isIso (i.hom.app A)
  have : IsIso (i.hom.app B).left := (Over.forget K).map_isIso (i.hom.app B)
  simp only [Over.comp_left] at w
  rw [← weakEquivalence_postcomp_iff _ (i.hom.app B).left,w,weakEquivalence_precomp_iff]

end Crisp.Tests
end RSTT.Triangulated
