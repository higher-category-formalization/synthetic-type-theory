import TriangulatedModel.SimplicialElim

/-!
# Stability of simplicial elimination and its computation

Uniqueness of the parameter name implies that the two maps to
the universal problem commute with every substitution. This proves
the substitution laws for both the output term and its path.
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


namespace Context

namespace Reflection
variable {Γ Δ : Cubes.{u}} (A : Family Γ) (M : Family A.reflection.total)
    (h : M.isSimp.Value) (a : (M.pull A.insertion).Value) (f : Δ ⟶ Γ)

abbrev reindex := M.pull (A.reflection.lift f)
abbrev witness : (reindex A M f).isSimp.Value := substitute h (A.reflection.lift f)

def premiseAt : ((reindex A M f).pull (A.pull f).insertion).Value :=
  ⟨A.lift f ≫ a.val,by
    have w : a.val ≫ M.d.p = A.insertion ≫ M.name := a.2
    change (_ ≫ _) ≫ M.d.p = (A.pull f).insertion ≫ A.reflection.lift f ≫ M.name
    rw [Category.assoc,w,← Category.assoc,← Family.insertion_pull,Category.assoc]⟩

theorem encode_pull :
    encode (A.pull f) (reindex A M f) (witness A M h f) = f ≫ encode A M h :=
  A.reflection.encode_pull (names A M h) f

theorem forward_pull :
    forward (A.pull f) (reindex A M f) (witness A M h f) = A.lift f ≫ forward A M h := by
  apply (original A.d M.d).square.hom_ext
  · rw [Category.assoc,forward_second,Family.lift_coord]
    exact forward_second _ _ _
  · rw [Category.assoc,forward_first,Family.lift_projection_assoc]
    exact (forward_first _ _ _).trans (congrArg (_ ≫ ·) (encode_pull A M h f))

theorem branch_pull :
    branch (A.pull f) (reindex A M f) (witness A M h f) (premiseAt A M a f) =
      A.lift f ≫ branch A M h a := by
  apply (condition A.d M.d).square.hom_ext
  · rw [Category.assoc,branch_second]
    exact branch_second _ _ _ _
  · rw [Category.assoc,branch_first]
    exact (branch_first _ _ _ _).trans (forward_pull A M h f)

theorem label_pull :
    label (A.pull f) (reindex A M f) (witness A M h f) (premiseAt A M a f) =
      f ≫ label A M h a := by
  have g := unique (A.pull f) (reindex A M f) (witness A M h f) (premiseAt A M a f)
  refine g.unique g.exists.choose_spec ⟨?_,A.lift f ≫ argument A M h a,?_,?_,?_⟩
  · rw [encode_pull]
    exact (Category.assoc _ _ _).trans (congrArg (f ≫ ·) (label_base A M h a))
  · rw [Category.assoc]
    exact (congrArg (A.lift f ≫ ·) (argument_first A M h a)).trans
      (A.lift_projection_assoc f _)
  · rw [Category.assoc,forward_pull]
    exact congrArg (A.lift f ≫ ·) (argument_second A M h a)
  · rw [Category.assoc,branch_pull]
    exact congrArg (A.lift f ≫ ·) (argument_ev A M h a)

theorem entry_pull :
    entry (A.pull f) (reindex A M f) (witness A M h f) (premiseAt A M a f) =
      A.lift f ≫ entry A M h a := by
  apply (source A.d M.d).square.hom_ext
  · rw [Category.assoc,entry_second,Family.lift_coord]
    exact entry_second _ _ _ _
  · rw [Category.assoc,entry_first,Family.lift_projection_assoc]
    exact (entry_first _ _ _ _).trans (congrArg (_ ≫ ·) (label_pull A M h a f))

theorem exit_pull :
    exit (A.pull f) (reindex A M f) (witness A M h f) (premiseAt A M a f) =
      A.reflection.lift f ≫ exit A M h a := by
  apply (target A.d M.d).square.hom_ext
  · rw [Category.assoc,exit_second,Family.lift_coord]
    exact exit_second _ _ _ _
  · rw [Category.assoc,exit_first,Family.lift_projection_assoc]
    exact (exit_first _ _ _ _).trans (congrArg (_ ≫ ·) (label_pull A M h a f))

theorem elim_pull :
    elim (A.pull f) (reindex A M f) (witness A M h f) (premiseAt A M a f) =
      substitute (elim A M h a) (A.reflection.lift f) := by
  apply Subtype.ext
  dsimp only [elim,substitute]
  rw [exit_pull,Category.assoc]
  rfl

theorem beta_pull :
    (beta (A.pull f) (reindex A M f) (witness A M h f) (premiseAt A M a f)).val =
      A.lift f ≫ (beta A M h a).val := by
  dsimp only [beta]
  rw [entry_pull,Category.assoc]
  rfl

end Reflection
end Context
end RSTT.Triangulated
