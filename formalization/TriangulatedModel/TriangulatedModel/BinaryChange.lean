import TriangulatedModel.BinaryRestriction
import TriangulatedModel.SubstitutePushout

/-! # Reindexing both injections of a binary coproduct -/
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

variable (X Y : Over B) (Q : Replacement (raw X Y)) (M : Over Q.q.left)

open Substitution
variable (K : Over B)

abbrev changed := raw (arg K X) (arg K Y)
abbrev firstIn := left (arg K X) (arg K Y)
abbrev secondIn := right (arg K X) (arg K Y)

def compare : changed X Y K ⟶ arg K (raw X Y) :=
  pushout.desc (arrow K (left X Y)) (arrow K (right X Y))
    (Over.OverMorphism.ext (initialIsInitial.hom_ext _ _))

theorem left_compare :
    firstIn X Y K ≫ compare X Y K = arrow K (left X Y) := pushout.inl_desc _ _ _

theorem right_compare :
    secondIn X Y K ≫ compare X Y K = arrow K (right X Y) := pushout.inr_desc _ _ _

theorem compare_left :
    (firstIn X Y K).left ≫ (compare X Y K).left = sub K (left X Y) :=
  congrArg (fun t => Over.Hom.left t) (left_compare X Y K)

theorem compare_right :
    (secondIn X Y K).left ≫ (compare X Y K).left = sub K (right X Y) :=
  congrArg (fun t => Over.Hom.left t) (right_compare X Y K)

instance iso_compare : IsIso (compare X Y K).left := by
  let p := pulled X Y K
  let j := (firstIn X Y K).left
  let k := (secondIn X Y K).left
  let i := p.desc j k ((pulled_void K).hom_ext _ _)
  have l : sub K (left X Y) ≫ i = j := p.inl_desc _ _ _
  have r : sub K (right X Y) ≫ i = k := p.inr_desc _ _ _
  have a : j ≫ (compare X Y K).left = sub K (left X Y) := compare_left _ _ _
  have b : k ≫ (compare X Y K).left = sub K (right X Y) := compare_right _ _ _
  refine ⟨i,?_,?_⟩
  · apply ((Over.forget K.left).map_isPushout (square (arg K X) (arg K Y))).hom_ext
    · change j ≫ _ = j ≫ 𝟙 _
      rw [← Category.assoc,a,l,Category.comp_id]
    · change k ≫ _ = k ≫ 𝟙 _
      rw [← Category.assoc,b,r,Category.comp_id]
  · apply p.hom_ext
    · rw [← Category.assoc,l,a]
      exact (Category.comp_id _).symm
    · rw [← Category.assoc,r,b]
      exact (Category.comp_id _).symm

variable [Fibration X.hom] [Fibration Y.hom]

def pull : Replacement (changed X Y K) := by
  have w := stable Q.i (sharp_raw X Y) (sharp Q.q) K
  obtain ⟨c,u⟩ := (mem_trivialCofibrations_iff _).mp w
  have : Mono (arrow K Q.i).left := (cof_iff _).mp c
  have : WeakEquivalence (arrow K Q.i).left := u
  exact ⟨arg K Q.q,compare X Y K ≫ arrow K Q.i,
    inferInstanceAs (Mono ((compare X Y K).left ≫ (arrow K Q.i).left)),
    inferInstanceAs (WeakEquivalence ((compare X Y K).left ≫ (arrow K Q.i).left)),
    arg_fib K Q.q⟩

theorem inl_change :
    inl (arg K X) (arg K Y) (pull X Y Q K) = arrow K (inl X Y Q) := by
  change firstIn X Y K ≫ compare X Y K ≫ arrow K Q.i = _
  rw [← Category.assoc,left_compare]
  exact Over.OverMorphism.ext (sub_comp K (left X Y) Q.i).symm

theorem inr_change :
    inr (arg K X) (arg K Y) (pull X Y Q K) = arrow K (inr X Y Q) := by
  change secondIn X Y K ≫ compare X Y K ≫ arrow K Q.i = _
  rw [← Category.assoc,right_compare]
  exact Over.OverMorphism.ext (sub_comp K (right X Y) Q.i).symm

end Binary
end HomotopyPushout
end RSTT.Triangulated
