import TriangulatedModel.BoundedPaths

/-!
# The tiny adjunction over a crisp parameter

The base is constant in the cubical direction and is an arbitrary
simplicial set in the homotopy direction. Precomposition fixes the
base, so the transported right adjoint is computed by the pullback
over the unit. Precomposition also preserves the slice product.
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
open Universe.Split
variable {K : SSet.{u}} (n : ℕ)

abbrev Fam (K : SSet.{u}) := Over (constant.obj K)

abbrev P : Fam K ⥤ Fam K := Over.post (X := constant.obj K) (Tiny.P n)
abbrev R : Fam K ⥤ Fam K :=
  Over.post (X := (Tiny.P n).obj (constant.obj K)) (Tiny.R n) ⋙
    Over.pullback ((Tiny.adj n).unit.app (constant.obj K))

def tiny : P n (K := K) ⊣ R n :=
  Over.postAdjunctionLeft (X := constant.obj K) (Tiny.adj n)

abbrev base : Over K ⥤ Fam K := Over.post constant
abbrev points : Fam K ⥤ Over K := Over.post (X := constant.obj K) point

def atBase : base (K := K) ⊣ points :=
  (Over.postAdjunctionLeft (X := K) constantPoint).ofNatIsoRight
    (Functor.isoWhiskerLeft points (Over.pullbackId (X := K)) ≪≫ Functor.rightUnitor points)

variable (D X : Fam K)

theorem R_hom : ((R n).obj D).hom = Tiny.witness n (U := constant.obj K) D.hom := rfl

theorem R_fib [Fibration D.hom] : Fibration ((R n).obj D).hom :=
  Tiny.fibration n (U := constant.obj K) D.hom

def productIso :
    (Tiny.P n).obj (pullback X.hom D.hom) ≅
      pullback ((Tiny.P n).map X.hom) ((Tiny.P n).map D.hom) :=
  ((IsPullback.of_hasPullback X.hom D.hom).map (Tiny.P n)).isoPullback

def commuteAt : (P n).obj ((product D).obj X) ≅ (product ((P n).obj D)).obj ((P n).obj X) :=
  Over.isoMk (productIso n D X) (by
    change _ ≫ pullback.snd _ _ ≫ (Tiny.P n).map D.hom =
      (Tiny.P n).map (pullback.snd _ _ ≫ D.hom)
    rw [← Category.assoc,Functor.map_comp]
    exact congrArg (· ≫ (Tiny.P n).map D.hom)
      ((IsPullback.of_hasPullback X.hom D.hom).map (Tiny.P n)).isoPullback_hom_snd)

theorem product_first :
    (commuteAt n D X).hom.left ≫ first ((P n).obj X) ((P n).obj D) =
      (Tiny.P n).map (first X D) :=
  ((IsPullback.of_hasPullback X.hom D.hom).map (Tiny.P n)).isoPullback_hom_fst

theorem product_second :
    (commuteAt n D X).hom.left ≫ second ((P n).obj X) ((P n).obj D) =
      (Tiny.P n).map (second X D) :=
  ((IsPullback.of_hasPullback X.hom D.hom).map (Tiny.P n)).isoPullback_hom_snd


theorem map_first {X Y : Fam K} (f : X ⟶ Y) :
    ((product D).map f).left ≫ first Y D = first X D ≫ f.left := pullback.lift_fst _ _ _

theorem map_second {X Y : Fam K} (f : X ⟶ Y) :
    ((product D).map f).left ≫ second Y D = second X D := pullback.lift_snd _ _ _

def commute : product D ⋙ P n ≅ P n ⋙ product ((P n).obj D) :=
  NatIso.ofComponents (commuteAt n D) (by
    intro X Y f
    change (P n).map ((product D).map f) ≫ (commuteAt n D Y).hom =
      (commuteAt n D X).hom ≫ (product ((P n).obj D)).map ((P n).map f)
    apply Over.OverMorphism.ext
    simp only [Over.comp_left]
    apply pullback.hom_ext (f := ((P n).obj Y).hom) (g := ((P n).obj D).hom)
    · change (_ ≫ _) ≫ first ((P n).obj Y) ((P n).obj D) = _ ≫ first ((P n).obj Y) ((P n).obj D)
      rw [Category.assoc,product_first,Category.assoc,map_first,← Category.assoc,product_first]
      change (Tiny.P n).map _ ≫ _ = _ ≫ (Tiny.P n).map _
      rw [← Functor.map_comp,map_first,Functor.map_comp]
    · change (_ ≫ _) ≫ second ((P n).obj Y) ((P n).obj D) = _ ≫ second ((P n).obj Y) ((P n).obj D)
      rw [Category.assoc,product_second,Category.assoc,map_second,product_second]
      change (Tiny.P n).map _ ≫ _ = _
      rw [← Functor.map_comp,map_second])

def commuteBase : base ⋙ product D ⋙ P n ≅ base ⋙ product ((P n).obj D) :=
  let e := Functor.isoWhiskerLeft base (commute n D)
  e

abbrev vertical (D : Fam K) := power D ⋙ points

def parameters : base ⋙ product D ⊣ vertical D := atBase.comp (adj D)

def transpose : R n ⋙ vertical D ≅ vertical ((P n).obj D) :=
  (((parameters D).comp (tiny n)).ofNatIsoLeft (commuteBase n D)).rightAdjointUniq
    (parameters ((P n).obj D))

end Crisp
end RSTT.Triangulated
