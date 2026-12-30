import TriangulatedModel.StrictCounit
import TriangulatedModel.StrictCodes

/-!
# Comparing the small box with the resolved box used in evaluation

A section over the small comprehension with values in the
resolved box is obtained by dependent elimination from the
same raw variable. Its graph is a weak equivalence.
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
open ModeAction
namespace StrictFlat

namespace World
open RSTT.ModalSTT
set_option maxRecDepth 4500
set_option maxHeartbeats 1100000

namespace Bridge
variable (G : World.{u+1}) (A : Fam G.lock) (h : A.d.Bounded)

abbrev small {G : World.{u+1}} (A : Fam G.lock) (h : A.d.Bounded) := Locked.boundedFactor .flat A.d h
abbrev target := G.boxTy A (G.choice A)
abbrev inclusion := G.includeAt A (small A h)
abbrev resolved := G.includeAt A (G.choice A)
abbrev input := (G.original A h).projection
abbrev comparisonType := (target G A).pull (input G A h)

@[reassoc] theorem inclusion_input : inclusion G A h ≫ input G A h = G.pop A :=
  G.drop_include A (small A h)

def start : ((comparisonType G A h).pull (inclusion G A h)).Value :=
  ⟨resolved G A ≫ (target G A).coord,by
    change (_ ≫ _) ≫ (target G A).d.p = _ ≫ input G A h ≫ (target G A).name
    rw [Category.assoc,(target G A).square.w,← Category.assoc]
    exact (congrArg (· ≫ (target G A).name) (G.drop_include A (G.choice A))).trans
      (inclusion_input_assoc G A h (target G A).name).symm⟩

def compare : (comparisonType G A h).Value :=
  G.recBox A (small A h) (comparisonType G A h) (start G A h)

def bridge : (G.original A h).total ⟶ (target G A).total :=
  (target G A).pair _ (compare G A h)

@[reassoc] theorem projection :
    bridge G A h ≫ (target G A).projection = input G A h :=
  (target G A).pair_projection _ _

@[reassoc] theorem enter :
    inclusion G A h ≫ bridge G A h = resolved G A := by
  apply (target G A).square.hom_ext
  · rw [Category.assoc,bridge,Family.pair_coord]
    exact congrArg Subtype.val (G.recBox_beta A (small A h) (comparisonType G A h) (start G A h))
  · rw [Category.assoc,projection,inclusion_input]
    exact (G.drop_include A (G.choice A)).symm

theorem weak : WeakEquivalence (bridge G A h) := by
  have : WeakEquivalence (inclusion G A h) :=
    (weakEquivalence_iff _).mpr (G.include_trivial A (small A h)).2
  rw [← weakEquivalence_precomp_iff (inclusion G A h),enter]
  exact (weakEquivalence_iff _).mpr (G.include_trivial A (G.choice A)).2

theorem intro (x : A.Value) :
    (G.original A h).graph (G.promote A (small A h) x) ≫ bridge G A h =
      (target G A).graph (G.promote A (G.choice A) x) := by
  rw [← graph_promote,Category.assoc,enter]
  exact G.graph_promote A _ _

end Bridge

end World
end StrictFlat
end Context
end RSTT.Triangulated
