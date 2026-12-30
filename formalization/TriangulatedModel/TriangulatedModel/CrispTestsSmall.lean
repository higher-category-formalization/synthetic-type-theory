import TriangulatedModel.CrispRules

/-!
# Small codes for the premises and conclusions of Axioms 5–7

Sections of the countable product inject into a countable product of
small types of sections. The two countable proof families therefore
stay at the input universe level. The boxes use the replacement of
the generic flat family.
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

namespace Crisp.Tests
open Universe.Split
variable {K : SSet.{u+1}}

theorem all_small (Z : ℕ → Fam K) (h : ∀ n, Universe.IsSmall (Z n).hom) :
    Universe.IsSmall (all Z).hom := by
  apply Universe.small_of_sections
  intro X x s
  have t : ∀ n, Small.{u} (Over.mk x ⟶ Z n) := fun n => Universe.small_sections (h n) x s
  let pack : (Over.mk x ⟶ all Z) → (∀ n, Over.mk x ⟶ Z n) := fun f n => f ≫ Pi.π Z n
  apply small_of_injective (f := pack)
  intro f g e
  exact Pi.hom_ext _ _ (fun n => congrFun e n)

variable {A B : Fam K} (f : A ⟶ B)
    (hA : Universe.HasCode A.hom) (hB : Universe.HasCode B.hom)

theorem target_code (f : A ⟶ B) (hA : Universe.HasCode A.hom) (hB : Universe.HasCode B.hom) :
    Universe.HasCode (predicate f).hom := by
  obtain ⟨s,t⟩ := (Universe.recognized _).mp hA
  obtain ⟨s',t'⟩ := (Universe.recognized _).mp hB
  exact (Universe.recognized _).mpr ⟨Universe.small_isEquiv s s' f,Fibers.proof_fibration _⟩

abbrev choose (Q : Shape) (hA : Universe.HasCode A.hom) : Box Q A :=
  factor _ (test_code Q A hA)

theorem choose_code (Q : Shape) (hA : Universe.HasCode A.hom) :
    Universe.HasCode (choose Q hA).q.hom :=
  (Universe.recognized _).mpr ⟨factor_bound _ (test_code Q A hA),(choose Q hA).fib⟩

abbrev cubesChosen (hA : Universe.HasCode A.hom) (n : ℕ) := choose (Shape.cube n) hA
abbrev simplicesChosen (hA : Universe.HasCode A.hom) (n : ℕ) := choose (Shape.chain ⦋n⦌) hA

theorem cube_code :
    Universe.HasCode (all (cubes f (cubesChosen hA) (cubesChosen hB))).hom := by
  refine (Universe.recognized _).mpr ⟨all_small _ ?_, tests_fib _ _ _⟩
  intro n
  exact Universe.small_isEquiv (factor_bound _ (test_code _ A hA))
    (factor_bound _ (test_code _ B hB)) _

theorem simplex_code :
    Universe.HasCode (all (simplices A (simplicesChosen hA)
      (simplicesChosen (Reflect.family_code hA)))).hom := by
  refine (Universe.recognized _).mpr ⟨all_small _ ?_, simplex_fib _ _ _⟩
  intro n
  exact Universe.small_isEquiv (factor_bound _ (test_code _ A hA))
    (factor_bound _ (test_code _ (reflect A) (Reflect.family_code hA))) _

theorem axis_code : Universe.HasCode (axis K).hom := by
  have s := Universe.small_of_cells (terminal.from interval.{u+1}) Simplicial.Test.interval_small
  exact (Universe.recognized _).mpr
    ⟨Universe.small_pullback Simplicial.Test.product s,axis_fibration⟩

include hA in
theorem premise_code : Universe.HasCode (predicate (line A)).hom :=
  target_code _ hA (maps_code _ _ axis_code hA)

theorem conclusion_code [Fibration A.hom] :
    Universe.HasCode (predicate (output A (factor A hA))).hom :=
  target_code _ ((Universe.recognized _).mpr ⟨factor_bound A hA,(factor A hA).fib⟩) hA

def implication5 [Fibration A.hom] :
    predicate (line A) ⟶ predicate (output A (factor A hA)) :=
  rule5 A (factor A hA)

def implication6 :
    all (cubes f (cubesChosen hA) (cubesChosen hB)) ⟶ predicate f := by
  have := ((Universe.recognized _).mp hA).2
  have := ((Universe.recognized _).mp hB).2
  exact rule6 _ _ _

def tuple7 :
    Over.mk (𝟙 (constant.obj K)) ⟶
      all (simplices A (simplicesChosen hA) (simplicesChosen (Reflect.family_code hA))) :=
  rule7 _ _ _

end Crisp.Tests
end RSTT.Triangulated
