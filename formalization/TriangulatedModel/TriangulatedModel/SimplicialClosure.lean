import TriangulatedModel.SplitSimplicialCodes

/-!
# Closure of simplicial displays

Local fibrations are closed under composition, dependent products
along arbitrary injective fibrations and identity types. In particular,
the domain of a dependent product need not be simplicial.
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


namespace Reflect.Model
open MonoidalCategory MonoidalClosed
variable {A B D E X Y : Cubes.{u}} (p : E ⟶ B) (q : D ⟶ E)

theorem pull {j : A ⟶ E} {f : X ⟶ B} {d : A ⟶ X} (s : IsPullback j d p f)
    (h : fib p) : fib d := by
  obtain ⟨_,w⟩ := (localized p).mp ((fib_iff _).mp h)
  exact (fib_iff _).mpr ((localized _).mpr
    ⟨(fibration_iff _).mpr ((fibrations _).of_isPullback s (mem_fibrations p)),
      Reflect.pull s w⟩)

theorem sigma (hp : fib p) (hq : fib q) : fib (q ≫ p) := by
  rw [fib_iff] at hp hq ⊢
  intro U V i m w
  have := hp i
  have := hq i
  constructor
  intro a b s
  have l : CommSq (a ≫ q) i p b := ⟨(Category.assoc _ _ _).trans s.w⟩
  have r : CommSq a i q l.lift := ⟨l.fac_left.symm⟩
  exact CommSq.HasLift.mk' ⟨r.lift,r.fac_left,by rw [← Category.assoc,r.fac_right,l.fac_right]⟩

theorem pi [Fibration p] (hq : fib q) : fib (Products.display p q) := by
  rw [fib_iff] at hq ⊢
  intro U V i m w
  constructor
  intro a b s
  apply Products.extend p q s
  intro g e
  let j : Over.mk (a ≫ Products.display p q) ⟶ Over.mk b := Over.homMk i s.w.symm
  have t := Universe.Split.change_square j (Over.mk p)
  have f : Fibration (pullback.fst b p) :=
    (fibration_iff _).mpr ((fibrations _).of_isPullback
      (IsPullback.of_hasPullback b p).flip (mem_fibrations p))
  have := Products.arg_mono p s.w.symm
  have : WeakEquivalence (restrict.map (Products.argument p s.w.symm)) :=
    (weak_iff _).mp (stable (pullback.fst b p) t ((weak_iff i).mpr w))
  have := hq (Products.argument p s.w.symm)
  have sq : CommSq g (Products.argument p s.w.symm) q (pullback.snd b p) :=
    ⟨e.trans (Universe.Split.change_second j (Over.mk p)).symm⟩
  exact ⟨sq.lift,sq.fac_left,sq.fac_right⟩

theorem mixed_right {i : X ⟶ Y} {j : A ⟶ D} [mi : Mono i] [mj : Mono j]
    [w : WeakEquivalence (restrict.map j)]
    (P : (curriedTensor Cubes.{u}).PushoutObjObj i j) :
    WeakEquivalence (restrict.map P.ι) := by
  rw [TinyInterval.Derived.weak_iff]
  intro d
  let e := Shape.incl.op.obj d
  exact ((mem_trivialCofibrations_iff _).mp
    ((kanQuillen_cartesian_pushoutProduct (row P e)
      ((SSet.modelCategoryQuillen.cofibration_iff _).mpr ((NatTrans.mono_iff_mono_app _).mp mi e))
      ((SSet.modelCategoryQuillen.cofibration_iff _).mpr ((NatTrans.mono_iff_mono_app _).mp mj e))).2
        (.inr ((TinyInterval.Derived.weak_iff _).mp w d)))).2

theorem exponent {i : X ⟶ Y} [Mono i] (hp : fib p) (P : internalHom.PullbackObjObj i p) :
    fib P.π := by
  rw [fib_iff] at hp ⊢
  intro M N j m w
  let Q := Functor.PushoutObjObj.ofHasPushout (curriedTensor Cubes.{u}) i j
  have := mixed_mono i Q
  have := mixed_right Q
  exact (ParametrizedAdjunction.hasLiftingProperty_iff internalHomAdjunction₂ Q P).mp (hp Q.ι)

theorem identity (hp : fib p) : fib (Identity.eval p) := by
  have : Mono (constant.map endInclusion.{u}) :=
    (NatTrans.mono_iff_mono_app _).mpr fun _ => inferInstanceAs (Mono endInclusion)
  exact pull _ (IsPullback.of_hasPullback _ _) (exponent p hp (Identity.boundary p))

end Reflect.Model
end RSTT.Triangulated
