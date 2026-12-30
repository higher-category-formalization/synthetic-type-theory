import TriangulatedModel.ModalMap
import TriangulatedModel.FlatPathChange

/-! # Naturality of the action on modal functions -/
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



open RSTT.LICS
namespace Context.Locked
open ModeAction


namespace Mapping
open Universe.Split
variable {Γ Δ : Cubes.{u}} (μ : Mode) (A B : Family ((lock μ).obj Γ))
    (P : Factor μ A) (Q : Factor μ B)

variable (f : (fn μ A B).Value) (k : Δ ⟶ Γ)
    (g : (fn μ (subst μ A k) (subst μ B k)).Value)
    (e : g.val = (lock μ).map k ≫ f.val)

private theorem body_eq {Γ : Cubes.{u}} (S : Family Γ) (D : Display.{u})
    (m n : S.total ⟶ D.V) (a : (S.pi (Family.mk D m)).Value)
    (b : (S.pi (Family.mk D n)).Value) (h : m = n) (e : a.val = b.val) :
    (S.body _ a).val = (S.body _ b).val := by
  subst n
  rw [show a = b from Subtype.ext e]

abbrev base : Over.mk (name μ (subst μ A k)) ⟶ Over.mk (name μ A) :=
  Over.homMk k (name_subst μ A k).symm

abbrev promoteLift : (domain μ (subst μ A k) P).total ⟶ (domain μ A P).total :=
  (RowProducts.tensor P.q).map (base μ A k)

@[reassoc] theorem promoteLift_projection :
    promoteLift μ A P k ≫ (domain μ A P).projection =
      (domain μ (subst μ A k) P).projection ≫ k :=
  pullback.lift_fst _ _ _

@[reassoc] theorem promoteLift_coord :
    promoteLift μ A P k ≫ (domain μ A P).coord = (domain μ (subst μ A k) P).coord :=
  pullback.lift_snd _ _ _

include e

theorem read_change :
    ((subst μ A k).body _ g).val =
      A.lift ((lock μ).map k) ≫ (A.body _ f).val := by
  refine Eq.trans ?_ (congrArg Subtype.val
    (A.body_change (B.pull A.projection) f ((lock μ).map k)))
  exact body_eq (subst μ A k) B.d ((subst μ A k).projection ≫ (lock μ).map k ≫ B.name)
    (A.lift ((lock μ).map k) ≫ A.projection ≫ B.name)
    g (A.change _ f _) (A.lift_projection_assoc _ _).symm e

theorem introduced_change :
    introduced μ (subst μ A k) (subst μ B k) Q g =
      lift μ A k ≫ introduced μ A B Q f := by
  rw [introduced,introduced,read_change μ A B f k g e,← bind_lift_assoc,
    Adjunction.homEquiv_naturality_left,Category.assoc]
  rfl

theorem body_change :
    (body μ (subst μ A k) (subst μ B k) P Q g).val =
      promoteLift μ A P k ≫ (body μ A B P Q f).val := by
  refine RowProducts.solve_subst P.i (target μ B Q).d.p (square μ A B P Q f)
    (base μ A k) (square μ (subst μ A k) (subst μ B k) P Q g) ?_ ?_ (trivial μ A P)
  · exact introduced_change μ A B Q f k g e
  · change (domain μ (subst μ A k) P).projection ≫ name μ (subst μ B k) =
      promoteLift μ A P k ≫ (domain μ A P).projection ≫ name μ B
    rw [name_subst]
    exact (promoteLift_projection_assoc μ A P k (name μ B)).symm

theorem action_change :
    (action μ (subst μ A k) (subst μ B k) P Q g).val = k ≫ (action μ A B P Q f).val := by
  let A' := subst μ A k
  let B' := subst μ B k
  let S := domain μ A P
  let S' := domain μ A' P
  refine Eq.trans ?_ (congrArg Subtype.val
    (S.lam_pull (output μ A B P Q) (body μ A B P Q f) k))
  refine lam_of_variables S.d (target μ B Q).d S'.name (k ≫ S.name)
    (output μ A' B' P Q).name (S.lift k ≫ (output μ A B P Q).name)
    (body μ A' B' P Q g) (substitute (body μ A B P Q f) (S.lift k)) (name_subst μ A k) ?_
  intro W x y ex ey
  have w : x ≫ promoteLift μ A P k = y ≫ S.lift k := by
    apply S.square.hom_ext
    · rw [Category.assoc,Category.assoc,Family.lift_coord]
      exact (congrArg (x ≫ ·) (promoteLift_coord μ A P k)).trans ey
    · rw [Category.assoc,Category.assoc,Family.lift_projection]
      exact (congrArg (x ≫ ·) (promoteLift_projection μ A P k)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k) ex).trans (Category.assoc _ _ _)))
  change x ≫ (body μ (subst μ A k) (subst μ B k) P Q g).val =
    y ≫ S.lift k ≫ (body μ A B P Q f).val
  rw [body_change μ A B P Q f k g e,← Category.assoc,w,Category.assoc]

end Mapping
end Context.Locked
end RSTT.Triangulated
