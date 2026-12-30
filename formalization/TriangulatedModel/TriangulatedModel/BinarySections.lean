import TriangulatedModel.BinaryDiagram

/-! # Restriction to each of the two summands -/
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

variable (X Y : Over B) (Q : CylinderCone (raw X Y)) (M : Over Q.q.left)


abbrev inl := left X Y ≫ Q.i
abbrev inr := right X Y ≫ Q.i
abbrev lhs := atMap (inl X Y Q) M
abbrev rhs := atMap (inr X Y Q) M
abbrev pair := (product (rhs X Y Q M)).obj (lhs X Y Q M)
abbrev l := fst (rhs X Y Q M) (lhs X Y Q M)
abbrev r := snd (rhs X Y Q M) (lhs X Y Q M)

variable {K : Over B}
def zip (a : K ⟶ lhs X Y Q M) (b : K ⟶ rhs X Y Q M) : K ⟶ pair X Y Q M :=
  Over.homMk (pullback.lift a.left b.left ((Over.w a).trans (Over.w b).symm))
    (by
      change _ ≫ pullback.snd _ _ ≫ _ = _
      rw [← Category.assoc,pullback.lift_snd]
      exact Over.w b)

theorem zip_l (a : K ⟶ lhs X Y Q M) (b : K ⟶ rhs X Y Q M) :
    zip X Y Q M a b ≫ l X Y Q M = a :=
  Over.OverMorphism.ext (pullback.lift_fst _ _ _)

theorem zip_r (a : K ⟶ lhs X Y Q M) (b : K ⟶ rhs X Y Q M) :
    zip X Y Q M a b ≫ r X Y Q M = b :=
  Over.OverMorphism.ext (pullback.lift_snd _ _ _)

theorem zip_ext {a b : K ⟶ pair X Y Q M} (u : a ≫ l X Y Q M = b ≫ l X Y Q M)
    (v : a ≫ r X Y Q M = b ≫ r X Y Q M) : a = b :=
  Over.OverMorphism.ext (pullback.hom_ext
    (congrArg (fun z => Over.Hom.left z) u) (congrArg (fun z => Over.Hom.left z) v))

def restriction : allSections M ⟶ pair X Y Q M :=
  zip X Y Q M (restrict (inl X Y Q) M) (restrict (inr X Y Q) M)

@[reassoc] theorem left_beta : restriction X Y Q M ≫ l X Y Q M = restrict (inl X Y Q) M :=
  zip_l _ _ _ _ _ _

@[reassoc] theorem right_beta : restriction X Y Q M ≫ r X Y Q M = restrict (inr X Y Q) M :=
  zip_r _ _ _ _ _ _

def merge (e : K ⟶ pair X Y Q M) : K ⟶ atMap Q.i M := by
  let a := Section.read (inl X Y Q) M (e ≫ l X Y Q M)
  let b := Section.read (inr X Y Q) M (e ≫ r X Y Q M)
  let t := pulled X Y K
  let w := (pulled_void K).hom_ext (sub K (exclude X) ≫ a) (sub K (exclude Y) ≫ b)
  refine write Q.i M (t.desc a b w) ?_
  apply t.hom_ext
  · rw [← Category.assoc,t.inl_desc,← Category.assoc,act_second,Category.assoc]
    exact read_over _ _ _
  · rw [← Category.assoc,t.inr_desc,← Category.assoc,act_second,Category.assoc]
    exact read_over _ _ _

@[reassoc] theorem merge_l (e : K ⟶ pair X Y Q M) :
    sub K (left X Y) ≫ Section.read Q.i M (merge X Y Q M e) =
      Section.read (inl X Y Q) M (e ≫ l X Y Q M) := by
  unfold merge
  rw [read_write]
  exact (pulled X Y K).inl_desc _ _ _

@[reassoc] theorem merge_r (e : K ⟶ pair X Y Q M) :
    sub K (right X Y) ≫ Section.read Q.i M (merge X Y Q M e) =
      Section.read (inr X Y Q) M (e ≫ r X Y Q M) := by
  unfold merge
  rw [read_write]
  exact (pulled X Y K).inr_desc _ _ _

end Binary
end HomotopyPushout
end RSTT.Triangulated
