import TriangulatedModel.IntervalSquare

/-!
# Constant functions in a slice

For a display p over B the test map sends an element of X
to the constant function on the fiber of p. Its lifting problems
are relative extension problems on pullbacks of p.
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


open MonoidalCategory CartesianMonoidalCategory

namespace Simplicial.Test

open Universe.Split

variable {A B C D : Cubes.{u}} (p : D ⟶ B) (X : Cubes.{u})

abbrev trivialFamily (A : Cubes.{u}) (X : Cubes.{u}) := Over.mk (fst A X)
abbrev sections := Products.result p (fst D X)

def coord (a : Over A) : (a ⟶ trivialFamily A X) ≃ (a.left ⟶ X) where
  toFun f := f.left ≫ snd _ _
  invFun g := Over.homMk (lift a.hom g) (lift_fst _ _)
  left_inv f := by
    apply Over.OverMorphism.ext
    apply CartesianMonoidalCategory.hom_ext
    · exact (lift_fst _ _).trans (Over.w f).symm
    · exact lift_snd _ _
  right_inv g := lift_snd _ _

def value (x : Over B) : (x ⟶ sections p X) ≃ (pullback x.hom p ⟶ X) :=
  ((Products.adj p).homEquiv _ _).symm.trans (coord X _)

def test : trivialFamily B X ⟶ sections p X :=
  (value p X _).symm (pullback.fst _ _ ≫ snd B X)

variable {x y : Over B} (j : x ⟶ y)

theorem natural (b : y ⟶ sections p X) :
    value p X x (j ≫ b) = changeBase j (Over.mk p) ≫ value p X y b := by
  unfold value
  rw [Equiv.trans_apply,Equiv.trans_apply,Adjunction.homEquiv_naturality_left_symm]
  exact Category.assoc (changeBase j (Over.mk p)) (((Products.adj p).homEquiv _ _).symm b).left (snd D X)

theorem restriction (a : x ⟶ trivialFamily B X) :
    value p X x (a ≫ test p X) = first x (Over.mk p) ≫ coord X x a := by
  rw [natural, test, Equiv.apply_symm_apply, ← Category.assoc]
  exact (congrArg (· ≫ snd B X) (change_first a (Over.mk p))).trans (Category.assoc _ _ _)

theorem coord_comp (a : y ⟶ trivialFamily B X) :
    coord X x (j ≫ a) = j.left ≫ coord X y a := Category.assoc j.left a.left (snd B X)

def Relative (p : D ⟶ B) (X : Cubes.{u}) {x y : Over B} (j : x ⟶ y) :=
  ∀ (a : x.left ⟶ X) (b : pullback y.hom p ⟶ X),
    first x (Over.mk p) ≫ a = changeBase j (Over.mk p) ≫ b →
      ∃ c : y.left ⟶ X, j.left ≫ c = a ∧ first y (Over.mk p) ≫ c = b

theorem relative_of_rlp (t : HasLiftingProperty j.left (test p X).left) :
    Relative p X j := by
  intro a b w
  let m := (coord X x).symm a
  let n := (value p X y).symm b
  have e : m ≫ test p X = j ≫ n := by
    apply (value p X x).injective
    rw [restriction,natural]
    unfold m n
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, w]
  have sq : CommSq m.left j.left (test p X).left n.left :=
    ⟨congrArg (fun u => Over.Hom.left u) e⟩
  let u : y ⟶ trivialFamily B X := Over.homMk sq.lift (by
    rw [← Over.w (test p X), ← Category.assoc, sq.fac_right, Over.w])
  have l : j ≫ u = m := Over.OverMorphism.ext sq.fac_left
  have r : u ≫ test p X = n := Over.OverMorphism.ext sq.fac_right
  exact ⟨coord X y u,by rw [← coord_comp,l]; exact Equiv.apply_symm_apply _ _,
    by rw [← restriction,r]; exact Equiv.apply_symm_apply _ _⟩

theorem rlp_of_relative (i : A ⟶ C) (h : ∀ (f : C ⟶ B),
    Relative p X (show Over.mk (i ≫ f) ⟶ Over.mk f from Over.homMk i rfl)) :
    HasLiftingProperty i (test p X).left := by
  constructor
  intro a b sq
  let f := b ≫ (sections p X).hom
  let m : Over.mk (i ≫ f) ⟶ trivialFamily B X := Over.homMk a (by
    rw [← Over.w (test p X), ← Category.assoc a,sq.w, Category.assoc]
    rfl)
  let n : Over.mk f ⟶ sections p X := Over.homMk b rfl
  let j : Over.mk (i ≫ f) ⟶ Over.mk f := Over.homMk i rfl
  have e : m ≫ test p X = j ≫ n := Over.OverMorphism.ext sq.w
  have u := congrArg (value p X _) e
  rw [restriction, natural] at u
  obtain ⟨c,l,r⟩ := h f _ _ u
  let z := (coord X (Over.mk f)).symm c
  have l' : j ≫ z = m := by
    apply (coord X _).injective
    rw [coord_comp]
    unfold z
    rw [Equiv.apply_symm_apply]
    exact l
  have r' : z ≫ test p X = n := by
    apply (value p X _).injective
    rw [restriction]
    unfold z
    rw [Equiv.apply_symm_apply]
    exact r
  exact CommSq.HasLift.mk' ⟨z.left,congrArg (fun v => Over.Hom.left v) l',
    congrArg (fun v => Over.Hom.left v) r'⟩

end Simplicial.Test
end RSTT.Triangulated
