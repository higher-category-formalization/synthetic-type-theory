import LeanFormalizations.CompleteSegalSpaces.BisimplicialReedyTrivialLifting
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.RightFibrationTrivialLiftingCancellation

/-!
# Cancellation for relative restriction

For U → V → W the relative restriction at the composite factors through
the restriction for V → W. The remaining factor is a pullback of the
restriction for U → V. The Kan condition needed for cancellation comes
from Reedy fibrancy and the monomorphism V → W.
-/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
open scoped SSet.modelCategoryQuillen

universe u

namespace RSTT.Simplicial.Transfer.Reedy

def Good {E A : BisimplicialSet.{u}} (p : E ⟶ A) : MorphismProperty SSet.{u} :=
  fun _ _ i => (monomorphisms SSet.{u}).rlp (relativeHorizontalRestriction p i)

private theorem restriction_comp (X : BisimplicialSet.{u}) {U V W : SSet.{u}}
    (i : U ⟶ V) (j : V ⟶ W) :
    horizontalRestriction X (i ≫ j) = horizontalRestriction X j ≫ horizontalRestriction X i := by
  ext d s
  exact Category.assoc _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem good_cancel {E A : BisimplicialSet.{u}} {p : E ⟶ A} (hp : IsReedyFibration p)
    {U V W : SSet.{u}} (i : U ⟶ V) (j : V ⟶ W) [Mono j]
    (hi : Good p i) (hij : Good p (i ≫ j)) : Good p j := by
  let a := horizontalWeightedLimitMap p U
  let b := horizontalWeightedLimitMap p V
  let v := horizontalRestriction A i
  let w := horizontalRestriction A j
  let t := horizontalRestriction A (i ≫ j)
  have et : t = w ≫ v := restriction_comp A i j
  let q : pullback a t ⟶ pullback a v :=
    pullback.lift (pullback.fst a t) (pullback.snd a t ≫ w)
      (by rw [pullback.condition, Category.assoc, ← et])
  have hq : IsPullback q (pullback.snd a t) (pullback.snd a v) w := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback a v)
    dsimp only [q]
    rw [pullback.lift_fst, ← et]
    exact IsPullback.of_hasPullback a t
  let r := relativeHorizontalRestriction p i
  have hr : r ≫ pullback.snd a v = b := relativeHorizontalRestriction_snd p i
  have big : IsPullback (pullback.fst b w) (pullback.snd b w) (r ≫ pullback.snd a v) w := by
    rw [hr]
    exact IsPullback.of_hasPullback b w
  let k := hq.lift (pullback.fst b w ≫ r) (pullback.snd b w)
    (by rw [Category.assoc, big.w])
  have hk : IsPullback (pullback.fst b w) k r q := IsPullback.of_bot' big hq
  have fac : relativeHorizontalRestriction p j ≫ k = relativeHorizontalRestriction p (i ≫ j) := by
    apply hq.hom_ext
    · rw [Category.assoc, hk.w.symm]
      apply pullback.hom_ext
      · simp only [Category.assoc, q, r, a, b, v, w, t, pullback.lift_fst,
          relativeHorizontalRestriction_fst, relativeHorizontalRestriction_fst_assoc,
          restriction_comp]
      · simp only [Category.assoc, q, r, a, b, v, w, t, pullback.lift_snd,
          relativeHorizontalRestriction_snd, relativeHorizontalRestriction_snd_assoc]
        rw [pullback.condition, relativeHorizontalRestriction_snd_assoc]
    · rw [Category.assoc, show k ≫ pullback.snd a t = pullback.snd b w from hq.lift_snd ..]
      exact (relativeHorizontalRestriction_snd p j).trans
        (relativeHorizontalRestriction_snd p (i ≫ j)).symm
  have hf := (isReedyFibration_iff_relativeHorizontalRestriction_mono p).mp hp j
  have hkan : (fibrations SSet.{u}) (relativeHorizontalRestriction p j) :=
    (SSet.modelCategoryQuillen.fibration_iff _).mp hf
  rw [LeanFormalizations.Quasicategories.kanFibrations_eq_left_inf_right] at hkan
  refine LeanFormalizations.Quasicategories.rlp_monomorphisms_of_rightFibrations_of_rlp_comp
    _ k hkan.2 ((monomorphisms SSet.{u}).rlp.of_isPullback hk hi) ?_
  rw [fac]
  exact hij

private inductive TransposeTests {E A : BisimplicialSet.{u}} (p : E ⟶ A) :
    MorphismProperty SSet.{u}
  | mk {U V : SSet.{u}} (j : U ⟶ V) (hj : Mono j) :
    TransposeTests p (relativeHorizontalRestriction (horizontalColumnFunctors.flip.map p) j)

/-- Horizontal weights with trivial relative restriction form a left
lifting class by transposing each vertical monomorphism test. -/
theorem good_llp {E A : BisimplicialSet.{u}} (p : E ⟶ A) :
    ∃ Q : MorphismProperty SSet.{u}, Good p = Q.llp := by
  refine ⟨TransposeTests p, ?_⟩
  ext U V i
  constructor
  · intro hi X Y g hg
    cases hg with
    | mk j hj =>
      exact (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose p i j).mp (hi j hj)
  · intro hi X Y j hj
    exact (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose p i j).mpr
      (hi _ (.mk j hj))

end RSTT.Simplicial.Transfer.Reedy
