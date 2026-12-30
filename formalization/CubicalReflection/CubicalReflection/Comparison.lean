import CubicalReflection.Image

/-! Tests obtained by pulling back actual Reedy fibrations.
Both the original and the reflected tests are computed on simplicial
spaces by restriction of the corresponding powered parameter. -/

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory
open LeanFormalizations.CompleteSegalSpaces
namespace TinyInterval.Derived
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem reedy_trivial {A B : Simplices.{u}} (p : A ⟶ B) :
    IsReedyTrivialFibration p ↔ trivialFibrations _ p := by
  have k : cofibrations Simplices.{u} = MorphismProperty.monomorphisms _ := by
    ext X Y i
    exact (cofibration_iff i).symm.trans (cof_iff i)
  rw [isReedyTrivialFibration_iff_rlp_monomorphisms,← cofibrations_rlp,k]

theorem embed_trivial {A B : Simplices.{u}} (p : A ⟶ B) (h : trivialFibrations _ p) :
    trivialFibrations _ (embed.map p) := by
  rw [← cofibrations_rlp] at *
  intro X Y i hi
  exact (inclusion.hasLiftingProperty_iff i p).mp
    (h _ (inclusion_quillen.map_cofibration _ hi))

theorem restrict_weak {A B : Cubes.{u}} (p : A ⟶ B) (h : WeakEquivalence p) :
    WeakEquivalence (restrict.map p) :=
  (weak_iff _).mpr fun i => (weak_iff _).mp h (Shape.incl.op.obj i)

/-- Pulling back a right Kan extension. In the forward direction only
weak equivalence is restricted. Fibrancy comes from the original Reedy
display and is not inferred from objectwise fibrancy. -/
theorem reedy_pull {A B : Simplices.{u}} {p : A ⟶ B} (hp : IsReedyFibration p)
    {X Y : Cubes.{u}} {f : X ⟶ Y} {g : X ⟶ embed.obj A} {b : Y ⟶ embed.obj B}
    (sq : IsPullback g f (embed.map p) b) :
    trivialFibrations _ f ↔
      IsReedyTrivialFibration (pullback.snd p ((inclusion.homEquiv _ _).symm b)) := by
  rw [reedy_trivial]
  let t := (inclusion.homEquiv _ _).symm b
  constructor
  · intro h
    have w := restrict_weak f ((mem_trivialFibrations_iff _).mp h).2
    have pb : IsPullback (inclusion.counit.app A) (restrict.map (embed.map p)) p
        (inclusion.counit.app B) := IsPullback.of_horiz_isIso
          ⟨(inclusion.counit.naturality p).symm⟩
    have s := (sq.map restrict).paste_horiz pb
    have he : s.isoPullback.hom ≫ pullback.snd p t = restrict.map f := s.isoPullback_hom_snd
    rw [mem_trivialFibrations_iff]
    exact ⟨(fibration_iff _).mpr ((fibrations _).of_isPullback (.of_hasPullback _ _)
      ((fibration_iff _).mp ((fib_iff p).mpr hp))),weakEquivalence_of_precomp_of_fac he⟩
  · intro h
    have e : b = inclusion.unit.app Y ≫ embed.map t :=
      ((inclusion.homEquiv _ _).apply_symm_apply b).symm
    have m := (IsPullback.of_hasPullback p t).map embed
    have w := embed_trivial _ h
    rw [e] at sq
    exact (trivialFibrations _).of_isPullback (IsPullback.of_right' sq m) w

/-- A Reedy display, evaluated on the restriction of the powered
universe by a specified operation. -/
structure ReedyTest (U : Cubes.{u}) (n : ℕ) where
  base : Simplices.{u}
  total : Simplices.{u}
  display : total ⟶ base
  fib : IsReedyFibration display
  evaluate : restrict.obj ((Tiny.P n).obj U) ⟶ base

namespace ReedyTest
variable {U X : Cubes.{u}} {n : ℕ} (D : ReedyTest U n)

abbrev value := inclusion.homEquiv _ _ D.evaluate

def test : Condition U n where
  total := pullback (embed.map D.display) D.value
  display := pullback.snd _ _
  fib := (fibration_iff _).mpr ((fibrations _).of_isPullback (.of_hasPullback _ _)
    ((fibration_iff _).mp (embed_fibration D.fib)))

def passes (b : X ⟶ U) :=
  IsReedyTrivialFibration
    (pullback.snd D.display (restrict.map ((Tiny.P n).map b) ≫ D.evaluate))

theorem compare (b : X ⟶ U) : D.test.passes b ↔ D.passes b := by
  have := D.test.fib
  unfold Condition.passes
  rw [Test.cubes,Test.good_iff]
  let a := (Tiny.P n).map b
  have s := (IsPullback.of_hasPullback D.test.display a).paste_horiz
    (IsPullback.of_hasPullback (embed.map D.display) D.value)
  rw [reedy_pull D.fib s,inclusion.homEquiv_naturality_left_symm,value,
    Equiv.symm_apply_apply]
  rfl

theorem reflected (R : Resolution X) (b : X ⟶ U)
    (b' : R.target ⟶ embed.obj (restrict.obj U))
    (h : R.unit ≫ b' = b ≫ inclusion.unit.app U) :
    D.test.filter.image.accepts b' ↔ D.passes (generated.counit.app X ≫ b) :=
  (D.test.filter.derived R b b' h).trans ((D.test.filter.left b).trans
    ((D.test.criterion _).trans (D.compare _)))

end ReedyTest
end
end TinyInterval.Derived
