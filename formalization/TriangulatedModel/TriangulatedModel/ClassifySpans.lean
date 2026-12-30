import TriangulatedModel.SpanContext

/-!
# Classification of diagrams of shape span

The maps of families into the three displays of the generic
span are cartesian. The two squares of arrows commute by the
computation rule of each universal function code.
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


namespace HomotopyPushout
open Universe Universe.Split
variable {B : Cubes.{u+1}} {A X Y Z : Over B}

open Branches Transport

namespace Spans

variable {z : B ⟶ base.{u}} {T : Over B} {t : T.left ⟶ Universe.Total}

theorem cartesian {x : base.{u} ⟶ U} (h : IsPullback t T.hom Universe.generic (z ≫ x)) :
    ∃ a : T.left ⟶ (fiber x).left,
      IsPullback a T.hom (fiber x).hom z ∧ a ≫ tag x = t := by
  let a := pullback.lift (T.hom ≫ z) t ((Category.assoc _ _ _).trans h.w.symm)
  have e : a ≫ tag x = t := pullback.lift_snd _ _ _
  refine ⟨a,?_,e⟩
  refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback x Universe.generic).flip
  rw [show a ≫ pullback.snd x Universe.generic = t from e]
  exact h

theorem result_ext {W : Cubes.{u+1}} {k l : W ⟶ Maps.base.{u}}
    {a b : W ⟶ Universe.Total} (h : a ≫ Universe.generic = k ≫ Maps.src)
    (t : b ≫ Universe.generic = l ≫ Maps.src) (w : k = l) (s : a = b) :
    Maps.result h = Maps.result t := by subst l b; rfl

theorem compute {k : base.{u} ⟶ Maps.base} {e : domain = k ≫ Maps.src}
    (a : A.left ⟶ (fiber domain).left) (h : IsPullback a A.hom (fiber domain).hom z)
    (d : Maps.Data B A.left) (c : z ≫ k = d.code)
    (w : a ≫ tag domain = d.arg) (p : A.hom = d.p) :
    a ≫ (map k e).left ≫ tag (result k) = d.val := by
  rw [map_value,Maps.result_natural]
  refine (result_ext _ (d.valid d.code d.code_ends) ?_ w).trans d.beta
  rw [← Category.assoc,h.w,Category.assoc,c,p]

structure Realizes (l : A ⟶ X) (r : A ⟶ Y) (z : B ⟶ base.{u}) where
  a : A.left ⟶ (fiber domain).left
  x : X.left ⟶ (fiber (result firstCode)).left
  y : Y.left ⟶ (fiber (result secondCode)).left
  ha : IsPullback a A.hom (fiber domain).hom z
  hx : IsPullback x X.hom (fiber (result firstCode)).hom z
  hy : IsPullback y Y.hom (fiber (result secondCode)).hom z
  hl : l.left ≫ x = a ≫ f.left
  hr : r.left ≫ y = a ≫ g.left

theorem realize (D : Input A X Y) (l : A ⟶ X) (r : A ⟶ Y) :
    Nonempty (Realizes l r (D.code l r)) := by
  obtain ⟨a,ha,wa⟩ := cartesian (T := A) (z := D.code l r) (x := domain)
    (t := D.u) (by rw [D.code_a];exact D.ha)
  obtain ⟨x,hx,wx⟩ := cartesian (T := X) (z := D.code l r) (x := result firstCode)
    (t := D.v) (by rw [D.code_x];exact D.hx)
  obtain ⟨y,hy,wy⟩ := cartesian (T := Y) (z := D.code l r) (x := result secondCode)
    (t := D.w) (by rw [D.code_y];exact D.hy)
  refine ⟨⟨a,x,y,ha,hx,hy,?_,?_⟩⟩
  · apply pullback.hom_ext
    · change (_ ≫ x) ≫ (fiber (result firstCode)).hom =
        (_ ≫ f.left) ≫ (fiber (result firstCode)).hom
      rw [Category.assoc,hx.w,← Category.assoc,Over.w,Category.assoc,Over.w,ha.w]
    · change (_ ≫ x) ≫ tag (result firstCode) = (_ ≫ f.left) ≫ tag (result firstCode)
      rw [Category.assoc,wx,Category.assoc a]
      exact (compute a ha (D.left l) (D.code_first l r) wa rfl).symm
  · apply pullback.hom_ext
    · change (_ ≫ y) ≫ (fiber (result secondCode)).hom =
        (_ ≫ g.left) ≫ (fiber (result secondCode)).hom
      rw [Category.assoc,hy.w,← Category.assoc,Over.w,Category.assoc,Over.w,ha.w]
    · change (_ ≫ y) ≫ tag (result secondCode) = (_ ≫ g.left) ≫ tag (result secondCode)
      rw [Category.assoc,wy,Category.assoc a]
      exact (compute a ha (D.right r) (D.code_second l r) wa rfl).symm

theorem all_spans (l : A ⟶ X) (r : A ⟶ Y)
    (a : HasCode A.hom) (x : HasCode X.hom) (y : HasCode Y.hom) :
    ∃ z, Nonempty (Realizes l r z) := by
  obtain ⟨D⟩ := input a x y
  exact ⟨_,realize D l r⟩

end Spans
end HomotopyPushout
end RSTT.Triangulated
