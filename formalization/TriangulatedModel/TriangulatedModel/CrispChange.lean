import TriangulatedModel.CrispInterval

/-!
# Base change of the crisp representing type and its counit

The right adjoint in a slice commutes with any reindexing of the
crisp parameter. Consequently the representing family and counit
can be chosen before the second flat variable is introduced.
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

variable {L : SSet.{u}} (A : Fam K)

abbrev coord : ((R n).obj A).left ⟶ (Tiny.R n).obj A.left := pullback.fst _ _

theorem square : IsPullback (coord n A) ((R n).obj A).hom
    ((Tiny.R n).map A.hom) ((Tiny.adj n).unit.app (constant.obj K)) :=
  IsPullback.of_hasPullback _ _

theorem counit_left :
    (ε n A).left = (Tiny.P n).map (coord n A) ≫ (Tiny.adj n).counit.app A.left := by
  change 𝟙 _ ≫ ((Tiny.P n).map (coord n A) ≫ (Tiny.adj n).counit.app A.left) = _
  exact Category.id_comp _

variable {A} {B : Fam L} {k : B.left ⟶ A.left} {i : L ⟶ K}
    (s : IsPullback k B.hom A.hom (constant.map i))

theorem unit_change (i : L ⟶ K) :
    constant.map i ≫ (Tiny.adj n).unit.app (constant.obj K) =
      (Tiny.adj n).unit.app (constant.obj L) ≫ (Tiny.R n).map (constant.map i) :=
  (Tiny.adj n).unit.naturality _

def change (s : IsPullback k B.hom A.hom (constant.map i)) :
    ((R n).obj B).left ⟶ ((R n).obj A).left :=
  (square n A).lift (coord n B ≫ (Tiny.R n).map k) (((R n).obj B).hom ≫ constant.map i)
    (by rw [Category.assoc,← Functor.map_comp,s.w,Functor.map_comp,
      ← Category.assoc,(square n B).w,Category.assoc,Category.assoc,unit_change])

theorem change_first (s : IsPullback k B.hom A.hom (constant.map i)) :
    change n s ≫ coord n A = coord n B ≫ (Tiny.R n).map k :=
  (square n A).lift_fst _ _ _

theorem change_second (s : IsPullback k B.hom A.hom (constant.map i)) :
    change n s ≫ ((R n).obj A).hom = ((R n).obj B).hom ≫ constant.map i :=
  (square n A).lift_snd _ _ _

theorem change_square (s : IsPullback k B.hom A.hom (constant.map i)) :
    IsPullback (change n s) ((R n).obj B).hom ((R n).obj A).hom (constant.map i) := by
  have := (Tiny.adj.{u} n).isRightAdjoint
  refine IsPullback.of_right ?_ (change_second n s) (square n A)
  rw [change_first,unit_change]
  exact (square n B).paste_horiz (s.map (Tiny.R n))

theorem ε_change (s : IsPullback k B.hom A.hom (constant.map i)) :
    (Tiny.P n).map (change n s) ≫ (ε n A).left = (ε n B).left ≫ k := by
  rw [counit_left,counit_left,← Category.assoc,← Functor.map_comp,change_first,
    Functor.map_comp,Category.assoc,Category.assoc]
  exact congrArg ((Tiny.P n).map (coord n B) ≫ ·) ((Tiny.adj n).counit.naturality k)

end Crisp
end RSTT.Triangulated
