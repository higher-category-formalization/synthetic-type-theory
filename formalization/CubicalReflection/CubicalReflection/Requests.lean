import CubicalReflection.Dependent
import CubicalReflection.Exchange
import HornLifts.Universal

/-! Relative inner horn and completeness tests on the actual family.
The input for the inner test is a square, precomposed with the monotone
inclusion of the triangle. For the Rezk test use a constant equivalence. -/
open CategoryTheory Limits Opposite HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial
namespace TinyInterval.Derived.Requests
open RSTT.Grothendieck.HornLifts
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

/-- Right adjoint to the object level. This retains all vertical simplices. -/
abbrev objects := evaluationRightAdjoint SSet.{u} (op ⦋0⦌)

variable {E B : SSet.{u}} {U X : Cubes.{u}} {n : ℕ}

theorem right_trivial (p : E ⟶ B) (hp : (monomorphisms SSet).rlp p) :
    IsReedyTrivialFibration (objects.map p) := by
  rw [isReedyTrivialFibration_iff_rlp_monomorphisms]
  intro A D i hi
  exact ((evaluationAdjunctionLeft SSet.{u} (op ⦋0⦌)).hasLiftingProperty_iff i p).mp
    (hp _ ((NatTrans.mono_iff_mono_app _).mp hi _))

abbrev arguments (U : Cubes.{u}) (n : ℕ) := (restrict.obj ((Tiny.P n).obj U)).obj (op ⦋0⦌)

def row (n : ℕ) (U : Cubes.{u}) (p : E ⟶ B) (hp : (monomorphisms SSet).rlp p)
    (v : arguments U n ⟶ B) : ReedyTest U n where
  base := objects.obj B
  total := objects.obj E
  display := objects.map p
  fib := (fib_iff _).mp ((mem_trivialFibrations_iff _).mp
    ((reedy_trivial _).mp (right_trivial p hp))).1
  evaluate := (evaluationAdjunctionLeft SSet.{u} (op ⦋0⦌)).homEquiv _ _ v

theorem passes (p : E ⟶ B) (hp : (monomorphisms SSet).rlp p)
    (v : arguments U n ⟶ B) (b : X ⟶ U) : (row n U p hp v).test.passes b := by
  rw [ReedyTest.compare, ReedyTest.passes, isReedyTrivialFibration_iff_rlp_monomorphisms]
  exact (monomorphisms _).rlp.of_isPullback (.of_hasPullback _ _)
    ((isReedyTrivialFibration_iff_rlp_monomorphisms _).mp (right_trivial p hp))

variable {Y Z : Simplices.{u}} (p : Y ⟶ Z) (h : Relative p)

def toTriangle (Z : Simplices.{u}) :
    arguments (embed.obj Z) 2 ⟶ horizontalWeightedLimit Z Δ[2] :=
  (embed.obj Z).map (Shape.chain_retract 2).choose.op ≫
    (inclusion.counit.app Z).app (op ⦋2⦌) ≫ (horizontalWeightedLimitStdSimplex Z 2).inv

def toConstant (Z : Simplices.{u}) :
    arguments (embed.obj Z) 0 ⟶ horizontalWeightedLimit Z SSet.coherentIso :=
  (inclusion.counit.app Z).app (op ⦋0⦌) ≫ (horizontalWeightedLimitStdSimplex Z 0).inv ≫
    horizontalRestriction Z (SSet.stdSimplex.isTerminalObj₀.from _)

abbrev comparison {K L : SSet.{u}} (i : K ⟶ L) : relativeHorizontalRestrictionTarget p i ⟶
    horizontalWeightedLimit Z L := pullback.snd _ _

def inner (h : Relative p) : ReedyTest (embed.obj Z) 2 :=
  row 2 _ (Dependent.project (relativeHorizontalRestriction p Λ[2,1].ι) (comparison p _))
    (Dependent.trivial _ _ (h.inner 0 1 (by decide) (by decide))) (toTriangle _)

def rezk (h : Relative p) : ReedyTest (embed.obj Z) 0 :=
  row 0 _ (Dependent.project (relativeHorizontalRestriction p SSet.coherentIso.sourceInclusion)
    (comparison p _)) (Dependent.trivial _ _ h.rezk) (toConstant _)

theorem horns (h : Relative p) (b : X ⟶ embed.obj Z) : (inner p h).test.passes b :=
  passes _ _ _ _

theorem complete (h : Relative p) (b : X ⟶ embed.obj Z) : (rezk p h).test.passes b :=
  passes _ _ _ _

end
end TinyInterval.Derived.Requests
