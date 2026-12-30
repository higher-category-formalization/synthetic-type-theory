import TriangulatedModel.BinaryRestriction
import TriangulatedModel.RestrictionAt

/-! # Dependent coproduct elimination at a selected parameter -/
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
variable {B : Cubes.{u}} {A X Y Z : Over B}

namespace Binary
open Section


theorem trivial_at (d : X ⟶ Y) (T : Over B)
    (h : ∀ (K L : Over B) (k : K ⟶ L) [Mono k.left] (_ : K ⟶ T) (_ : L ⟶ T)
      (m : K ⟶ X) (n : L ⟶ Y), m ≫ d = k ≫ n → ∃ z : L ⟶ X, k ≫ z = m ∧ z ≫ d = n) :
    trivialFibrations _ (sub T d) := by
  rw [← cofibrations_rlp]
  intro U V j hj
  constructor
  intro a b sq
  let x := b ≫ first T Y
  let t : Over.mk (x ≫ T.hom) ⟶ T := Over.homMk x rfl
  let L := Over.mk (x ≫ T.hom)
  let K := Over.mk (j ≫ L.hom)
  let k : K ⟶ L := Over.homMk j rfl
  have : Mono k.left := (cof_iff j).mp ((cofibration_iff _).mpr hj)
  have u : a ≫ first T X = j ≫ x := by
    unfold x
    rw [← Category.assoc,← sq.w,Category.assoc,act_first]
  let n : L ⟶ Y := Over.homMk (b ≫ second T Y) (by
    change _ = (b ≫ first T _) ≫ _
    rw [Category.assoc,← pullback.condition,Category.assoc])
  let m : K ⟶ X := Over.homMk (a ≫ second T X) (by
    change _ = j ≫ x ≫ T.hom
    rw [Category.assoc,← pullback.condition,← Category.assoc,u,Category.assoc])
  have e : m ≫ d = k ≫ n := by
    apply Over.OverMorphism.ext
    change (a ≫ second T _) ≫ d.left = j ≫ b ≫ second T _
    rw [Category.assoc,← act_second,← Category.assoc,sq.w,Category.assoc]
  obtain ⟨z,l,r⟩ := h K L k (k ≫ t) t m n e
  have s : x ≫ T.hom = z.left ≫ X.hom := (Over.w z).symm
  let v := pullback.lift x z.left s
  have w : v ≫ first T X = x := pullback.lift_fst _ _ _
  have p : v ≫ second T X = z.left := pullback.lift_snd _ _ _
  refine CommSq.HasLift.mk' ⟨v,?_,?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc,w,u]
    · rw [Category.assoc,p]
      exact congrArg (fun t => Over.Hom.left t) l
  · apply pullback.hom_ext
    · rw [Category.assoc,act_first,w]
    · rw [Category.assoc,act_second,← Category.assoc,p]
      exact congrArg (fun t => Over.Hom.left t) r

variable (X Y : Over B) (Q : CylinderCone (raw X Y)) (M : Over Q.q.left)
    [Fibration M.hom] (T : Over B)
    (h : ∀ (K : Over B) (_ : K ⟶ T), trivialCofibrations _ (sub K Q.i))

include h

theorem restrict_at :
    trivialFibrations _ (sub T (restriction X Y Q M)) := by
  apply trivial_at
  intro K L k _ s t m n e
  obtain ⟨z,u,v⟩ := Section.extend_at Q.i M k (h K s) (h L t) m
    (merge X Y Q M n) (component X Y Q M k m n e)
  exact ⟨z,u,recover X Y Q M z n v⟩

theorem inhabit [Fibration X.hom] [Fibration Y.hom] :
    ∃ b : T.left ⟶ Fibers.isEquiv (restriction X Y Q M),
      b ≫ Fibers.proof (restriction X Y Q M) = T.hom := by
  have := pair_fibration X Y Q M
  have : Fibration (allSections M).hom := Products.fibration _ _
  exact (Fibers.detects _ _).mpr
    ((mem_trivialFibrations_iff _).mp (restrict_at X Y Q M T h)).2

end Binary
end HomotopyPushout
end RSTT.Triangulated
