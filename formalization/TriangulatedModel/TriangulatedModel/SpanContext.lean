import TriangulatedModel.AllPushoutMotives

/-!
# The context of small spans

The pullback of the two source maps on the universe of arrows
carries three small families and two projections of the generic
span. Every span of classified displays maps into this context
by naming each arrow with its two chosen endpoints.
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

abbrev base := pullback Maps.src.{u} Maps.src
abbrev firstCode := pullback.fst Maps.src.{u} Maps.src
abbrev secondCode := pullback.snd Maps.src.{u} Maps.src
abbrev domain := firstCode.{u} ≫ Maps.src
abbrev result (k : base.{u} ⟶ Maps.base) := k ≫ Maps.tgt
abbrev fiber (x : base.{u} ⟶ U.{u}) := Over.mk (pullback.fst x Universe.generic)
abbrev tag (x : base.{u} ⟶ U.{u}) := pullback.snd x Universe.generic

theorem coded (x : base.{u} ⟶ U.{u}) : HasCode (fiber x).hom :=
  ⟨x,tag x,(IsPullback.of_hasPullback _ _).flip⟩

instance fib (x : base.{u} ⟶ U.{u}) : Fibration (fiber x).hom :=
  Maps.first_fib _

variable (k : base.{u} ⟶ Maps.base) (e : domain = k ≫ Maps.src)

theorem valid (e : domain = k ≫ Maps.src) :
    tag domain ≫ Universe.generic = ((fiber domain).hom ≫ k) ≫ Maps.src := by
  have w : tag domain.{u} ≫ Universe.generic = (fiber domain).hom ≫ domain :=
    pullback.condition.symm
  exact w.trans ((congrArg ((fiber domain).hom ≫ ·) e).trans (Category.assoc _ _ _).symm)

def map (e : domain = k ≫ Maps.src) : fiber domain ⟶ fiber (result k) :=
  Over.homMk (pullback.lift (fiber domain).hom (Maps.result (valid k e))
    ((Category.assoc _ _ _).symm.trans (Maps.result_over _).symm))
    (pullback.lift_fst _ _ _)

theorem map_value :
    (map k e).left ≫ tag (result k) = Maps.result (valid k e) := pullback.lift_snd _ _ _

abbrev f := map firstCode.{u} rfl
abbrev g := map secondCode.{u} pullback.condition

structure Input (A X Y : Over B) where
  a : B ⟶ U.{u}
  x : B ⟶ U.{u}
  y : B ⟶ U.{u}
  u : A.left ⟶ Universe.Total
  v : X.left ⟶ Universe.Total
  w : Y.left ⟶ Universe.Total
  ha : IsPullback u A.hom Universe.generic a
  hx : IsPullback v X.hom Universe.generic x
  hy : IsPullback w Y.hom Universe.generic y

theorem input (a : HasCode A.hom) (x : HasCode X.hom) (y : HasCode Y.hom) :
    Nonempty (Input A X Y) := by
  obtain ⟨a,u,ha⟩ := a
  obtain ⟨x,v,hx⟩ := x
  obtain ⟨y,w,hy⟩ := y
  exact ⟨⟨a,x,y,u,v,w,ha,hx,hy⟩⟩

namespace Input
variable (D : Input A X Y) (l : A ⟶ X) (r : A ⟶ Y)

def left : Maps.Data B A.left :=
  ⟨D.a,D.x,A.hom,D.u,l.left ≫ D.v,D.ha,
    by rw [Category.assoc,D.hx.w,← Category.assoc,Over.w]⟩

def right : Maps.Data B A.left :=
  ⟨D.a,D.y,A.hom,D.u,r.left ≫ D.w,D.ha,
    by rw [Category.assoc,D.hy.w,← Category.assoc,Over.w]⟩

def code : B ⟶ base := pullback.lift (D.left l).code (D.right r).code
  ((D.left l).code_src.trans (D.right r).code_src.symm)

theorem code_first : D.code l r ≫ firstCode = (D.left l).code := pullback.lift_fst _ _ _
theorem code_second : D.code l r ≫ secondCode = (D.right r).code := pullback.lift_snd _ _ _

theorem code_a : D.code l r ≫ domain = D.a := by
  rw [domain,← Category.assoc,code_first,Maps.Data.code_src];rfl

theorem code_x : D.code l r ≫ result firstCode = D.x := by
  rw [result,← Category.assoc,code_first,Maps.Data.code_tgt];rfl

theorem code_y : D.code l r ≫ result secondCode = D.y := by
  rw [result,← Category.assoc,code_second,Maps.Data.code_tgt];rfl

end Input
end Spans
end HomotopyPushout
end RSTT.Triangulated
