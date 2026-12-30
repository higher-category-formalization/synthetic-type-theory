import TriangulatedModel.BinarySections

/-!
# The dependent universal property of a binary coproduct

Lift against arbitrary monomorphisms. Merge the two sections on
the unreplaced coproduct, then extend across the replacement.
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
variable {B : Cubes.{u}} {A X Y Z : Over B}

namespace Binary
open Section

section General
variable (X Y : Over B) (Q : CylinderCone (raw X Y)) (M : Over Q.q.left)


variable {K H : Over B}

theorem component (j : K ⟶ H) (m : K ⟶ allSections M) (n : H ⟶ pair X Y Q M)
    (w : m ≫ restriction X Y Q M = j ≫ n) :
    m ≫ restrict Q.i M = j ≫ merge X Y Q M n := by
  apply read_ext
  rw [read_restrict,read_natural]
  apply (pulled X Y K).hom_ext
  · have h : sub K (left X Y) ≫ changeBase j _ = changeBase j X ≫ sub H (left X Y) :=
      congrArg (fun z => Over.Hom.left z) ((act (left X Y)).naturality j).symm
    rw [← Category.assoc _ (changeBase j _),h,Category.assoc,merge_l,← read_natural,
      ← Category.assoc j,← w,Category.assoc,left_beta,read_restrict]
    exact (congrArg (· ≫ run M m) (sub_comp K (left X Y) Q.i)).trans
      (Category.assoc _ _ _) |>.symm
  · have h : sub K (right X Y) ≫ changeBase j _ = changeBase j Y ≫ sub H (right X Y) :=
      congrArg (fun z => Over.Hom.left z) ((act (right X Y)).naturality j).symm
    rw [← Category.assoc _ (changeBase j _),h,Category.assoc,merge_r,← read_natural,
      ← Category.assoc j,← w,Category.assoc,right_beta,read_restrict]
    exact (congrArg (· ≫ run M m) (sub_comp K (right X Y) Q.i)).trans
      (Category.assoc _ _ _) |>.symm

theorem recover (z : K ⟶ allSections M) (n : K ⟶ pair X Y Q M)
    (h : z ≫ restrict Q.i M = merge X Y Q M n) :
    z ≫ restriction X Y Q M = n := by
  apply zip_ext
  · rw [Category.assoc,left_beta]
    apply read_ext
    rw [read_restrict]
    refine Eq.trans (congrArg (· ≫ run M z) (sub_comp K (left X Y) Q.i)) ?_
    rw [Category.assoc,← read_restrict,h,merge_l]
  · rw [Category.assoc,right_beta]
    apply read_ext
    rw [read_restrict]
    refine Eq.trans (congrArg (· ≫ run M z) (sub_comp K (right X Y) Q.i)) ?_
    rw [Category.assoc,← read_restrict,h,merge_r]

theorem pair_fibration [Fibration X.hom] [Fibration Y.hom] [Fibration M.hom] : Fibration (pair X Y Q M).hom := by
  have t : Fibration (lhs X Y Q M).hom := atMap_fibration _ M (sharp X)
  have u : Fibration (rhs X Y Q M).hom := atMap_fibration _ M (sharp Y)
  have w : Fibration (second (lhs X Y Q M) (rhs X Y Q M)) := (fibration_iff _).mpr
    ((fibrations _).of_isPullback (IsPullback.of_hasPullback _ _) (mem_fibrations _))
  exact inferInstanceAs (Fibration (second (lhs X Y Q M) (rhs X Y Q M) ≫ (rhs X Y Q M).hom))

end General


variable (X Y : Over B) (Q : Replacement (raw X Y)) (M : Over Q.q.left)

variable {K H : Over B}
variable [Fibration X.hom] [Fibration Y.hom] [Fibration M.hom]

theorem extend (j : K ⟶ H) [Mono j.left]
    (m : K ⟶ allSections M) (n : H ⟶ pair X Y Q M)
    (w : m ≫ restriction X Y Q M = j ≫ n) :
    ∃ z : H ⟶ allSections M, j ≫ z = m ∧ z ≫ restriction X Y Q M = n := by
  obtain ⟨z,u,v⟩ := Section.extend Q.i M (sharp_raw X Y) (sharp Q.q) j m
    (merge X Y Q M n) (component X Y Q M j m n w)
  exact ⟨z,u,recover X Y Q M z n v⟩

theorem trivial : trivialFibrations _ (restriction X Y Q M).left := by
  rw [← cofibrations_rlp]
  intro K L j hj
  constructor
  intro a b sq
  let x := b ≫ (pair X Y Q M).hom
  let k : Over.mk (j ≫ x) ⟶ Over.mk x := Over.homMk j rfl
  have : Mono k.left := (cof_iff j).mp ((cofibration_iff _).mpr hj)
  let m : Over.mk (j ≫ x) ⟶ allSections M := Over.homMk a (by
    rw [← Over.w (restriction X Y Q M),← Category.assoc a,sq.w,Category.assoc]
    rfl)
  let n : Over.mk x ⟶ pair X Y Q M := Over.homMk b rfl
  obtain ⟨z,u,v⟩ := extend X Y Q M k m n (Over.OverMorphism.ext sq.w)
  exact CommSq.HasLift.mk' ⟨z.left,congrArg (fun t => Over.Hom.left t) u,
    congrArg (fun t => Over.Hom.left t) v⟩

theorem witness :
    ∃ e : B ⟶ Fibers.isEquiv (restriction X Y Q M),
      e ≫ Fibers.proof (restriction X Y Q M) = 𝟙 _ := by
  have := pair_fibration X Y Q M
  have : Fibration (allSections M).hom := Products.fibration Q.q.hom M.hom
  have := ((mem_trivialFibrations_iff _).mp (trivial X Y Q M)).2
  exact (Fibers.detects _ _).mpr (Fibers.total _ _)

end Binary
end HomotopyPushout
end RSTT.Triangulated
