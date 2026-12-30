import TriangulatedModel.SpecLocal

/-!
# Base change for evaluation of a candidate

The transpose of a candidate counit takes values in R A. After
specialization the resulting map is an isomorphism if its evaluation
is a pullback square. Ordinary parameters and parameters from a second
flat variable may both vary.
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

namespace Crisp.Spec
open Universe.Split
variable {K L : SSet.{u}} {A B C : Fam K}

theorem local_of_square {i : L ⟶ K} (m : A ⟶ B)
    {X : Cubes.{u}} {a : X ⟶ A.left} {q : X ⟶ constant.obj L}
    (s : IsPullback a q A.hom (constant.map i))
    (u : IsPullback (a ≫ m.left) q B.hom (constant.map i)) : Local i m := by
  intro t r e
  let lift (f : t ⟶ A) := s.lift f.left r ((Over.w f).trans e.symm)
  have l (f : t ⟶ A) : lift f ≫ a = f.left := s.lift_fst _ _ _
  have d (f : t ⟶ A) : lift f ≫ q = r := s.lift_snd _ _ _
  constructor
  · intro f g h
    have w : lift f = lift g := by
      apply u.hom_ext
      · rw [← Category.assoc,l,← Category.assoc,l]
        exact congrArg (fun z => Over.Hom.left z) h
      · rw [d,d]
    exact Over.OverMorphism.ext ((l f).symm.trans (w ▸ l g))
  · intro g
    let w := u.lift g.left r ((Over.w g).trans e.symm)
    have wq : w ≫ q = r := u.lift_snd _ _ _
    refine ⟨Over.homMk (w ≫ a) (by rw [Category.assoc,s.w,← Category.assoc,wq,e]),?_⟩
    exact Over.OverMorphism.ext ((Category.assoc _ _ _).trans (u.lift_fst _ _ _))

abbrev pull (j : L ⟶ K) (D : Fam K) : Fam L :=
  Over.mk (first (base.obj (Over.mk j)) D)

abbrev tag (j : L ⟶ K) (D : Fam K) :
    (pull j D).left ⟶ D.left := second (base.obj (Over.mk j)) D

theorem square (j : L ⟶ K) (D : Fam K) :
    IsPullback (tag j D) (pull j D).hom D.hom (constant.map j) :=
  (IsPullback.of_hasPullback _ _).flip

theorem pull_fib (j : L ⟶ K) (D : Fam K) [Fibration D.hom] : Fibration (pull j D).hom :=
  (fibration_iff _).mpr ((fibrations _).of_isPullback (square j D) (mem_fibrations _))

theorem pull_code {J N : SSet.{u+1}} (j : J ⟶ N) (D : Fam N)
    (h : Universe.HasCode D.hom) : Universe.HasCode (pull j D).hom := h.pull (square j D)

def Good {t : Fam K} (g : (product A).obj t ⟶ B) :=
  IsPullback g.left (first t A) B.hom t.hom

theorem Good.reindex {t t' : Fam K} {g : (product A).obj t ⟶ B}
    (h : Good (A := A) g) (j : t' ⟶ t) :
    Good (A := A) ((product A).map j ≫ g) :=
  by
    have w := (Universe.Split.change_square j A).flip.paste_horiz h
    rw [Over.w] at w
    exact w

variable (n : ℕ) (D A : Fam K) (i : L ⟶ K)

abbrev Lift := (product D).obj (base.obj (Over.mk i)) ⟶ (R n).obj A

abbrev target : ((R n).obj (pull i A)).left ⟶ ((R n).obj A).left :=
  Crisp.change n (A := A) (B := pull i A) (square i A)

theorem target_square : IsPullback (target n A i) ((R n).obj (pull i A)).hom
    ((R n).obj A).hom (constant.map i) :=
  Crisp.change_square n (A := A) (B := pull i A) (square i A)

def induced (g : Lift n D A i) : pull i D ⟶ (R n).obj (pull i A) :=
  Over.homMk ((target_square n A i).lift g.left (pull i D).hom
    ((Over.w g).trans (square i D).w)) ((target_square n A i).lift_snd _ _ _)

theorem induced_tag (g : Lift n D A i) :
    (induced n D A i g).left ≫ target n A i = g.left :=
  (target_square n A i).lift_fst _ _ _

variable {M : SSet.{u}} (j : M ⟶ L)

abbrev reindex : Over.mk (j ≫ i) ⟶ Over.mk i := Over.homMk j rfl

theorem specializes (g : Lift n D A i)
    (h : Good (A := D) ((product D).map (base.map (reindex i j)) ≫ g)) :
    Local j (induced n D A i g) := by
  let v := base.map (reindex i j)
  let a := ((product D).map v).left
  let q := (pull (j ≫ i) D).hom
  have e : IsPullback a q (pull i D).hom (constant.map j) := (Universe.Split.change_square v D).flip
  apply local_of_square _ e
  refine IsPullback.of_right ?_ ?_ (target_square n A i)
  · rw [Category.assoc,induced_tag,← Functor.map_comp]
    exact h
  · rw [Category.assoc,Over.w]
    exact e.w

end Crisp.Spec
end RSTT.Triangulated
