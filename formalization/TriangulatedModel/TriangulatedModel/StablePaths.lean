import TriangulatedModel.SmallPaths

/-!
# Stability of the small diagonal factorization

For any change of base, take any pullback of the endpoint fibration
along the induced map of pairs. The induced reflexivity section is the
pullback of the original one, and it is again a trivial cofibration.
The proof uses the trivial fibration forgetting the second endpoint.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
attribute [local instance] kanQuillenModelCategory

namespace Identity
variable {D E B X Z : Cubes.{u}} {p : E ⟶ B} {d : D ⟶ X} {i : D ⟶ E} {j : X ⟶ B}
    (s : IsPullback i d p j)

def pairs (s : IsPullback i d p j) : pullback d d ⟶ pullback p p :=
  pullback.lift (left d ≫ i) (right d ≫ i)
    (by rw [Category.assoc,s.w,Category.assoc,s.w,← Category.assoc,← Category.assoc (right d)]
        exact congrArg (· ≫ j) (show left d ≫ d = right d ≫ d from pullback.condition))

@[reassoc] theorem pairs_left (s : IsPullback i d p j) :
    pairs s ≫ left p = left d ≫ i := pullback.lift_fst _ _ _

@[reassoc] theorem pairs_right (s : IsPullback i d p j) :
    pairs s ≫ right p = right d ≫ i := pullback.lift_snd _ _ _

@[reassoc] theorem diagonal_left (d : D ⟶ X) :
    diagonal d ≫ left d = 𝟙 _ := pullback.lift_fst _ _ _

@[reassoc] theorem diagonal_right (d : D ⟶ X) :
    diagonal d ≫ right d = 𝟙 _ := pullback.lift_snd _ _ _

theorem diagonal_pairs (s : IsPullback i d p j) :
    diagonal d ≫ pairs s = i ≫ diagonal p := by
  apply pullback.hom_ext
  · change _ ≫ left p = _ ≫ left p
    rw [Category.assoc,pairs_left,diagonal_left_assoc,
      Category.assoc,diagonal_left,Category.comp_id]
  · change _ ≫ right p = _ ≫ right p
    rw [Category.assoc,pairs_right,diagonal_right_assoc,
      Category.assoc,diagonal_right,Category.comp_id]

theorem pairs_square (s : IsPullback i d p j) : IsPullback (pairs s) (left d) (left p) i := by
  refine IsPullback.of_right ?_ (pairs_left s) (IsPullback.of_hasPullback p p).flip
  change IsPullback (pairs s ≫ right p) (left d) p (i ≫ p)
  rw [pairs_right,s.w]
  exact (IsPullback.of_hasPullback d d).flip.paste_horiz s

variable {k : Z ⟶ Path p} {e : Z ⟶ pullback d d}
    (t : IsPullback k e (eval p) (pairs s))

theorem stable_refl [Fibration p] (t : IsPullback k e (eval p) (pairs s)) :
    ∃ r : D ⟶ Z, r ≫ e = diagonal d ∧ IsPullback r i k (refl p) ∧
      trivialCofibrations _ r := by
  let r := t.lift (i ≫ refl p) (diagonal d)
    (by rw [Category.assoc,refl_over,diagonal_pairs])
  have rk : r ≫ k = i ≫ refl p := t.lift_fst _ _ _
  have re : r ≫ e = diagonal d := t.lift_snd _ _ _
  have rl : r ≫ e ≫ left d = 𝟙 _ := by rw [← Category.assoc,re,diagonal_left]
  have hl : refl p ≫ eval p ≫ left p = 𝟙 _ := by rw [← Category.assoc,refl_over,diagonal_left]
  have u : IsPullback k (e ≫ left d) (eval p ≫ left p) i := t.paste_vert (pairs_square s)
  refine ⟨r,re,IsPullback.of_right ?_ rk u.flip,?_⟩
  · rw [rl,hl]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  · have h : trivialFibrations _ (eval p ≫ left p) :=
      (trivialFibrations _).of_isPullback (source_square p) (problem_trivial _)
    have h' := (trivialFibrations _).of_isPullback u h
    have : WeakEquivalence (e ≫ left d) := (weakEquivalence_iff _).mpr h'.2
    exact ⟨(cofibration_iff _).mp ((cof_iff _).mpr (mono_of_mono_fac rl)),
      (weakEquivalence_iff _).mp (weakEquivalence_of_postcomp_of_fac rl)⟩

end Identity

namespace Universe
open Identity

theorem HasCode.stable_diagonal {D E B X Z : Cubes.{u+1}} {p : E ⟶ B} {d : D ⟶ X}
    {i : D ⟶ E} {j : X ⟶ B} {k : Z ⟶ Path p} {e : Z ⟶ pullback d d}
    (hp : HasCode p) (s : IsPullback i d p j) (t : IsPullback k e (eval p) (pairs s)) :
    HasCode e ∧ ∃ r : D ⟶ Z, r ≫ e = Identity.diagonal d ∧ IsPullback r i k (refl p) ∧
      trivialCofibrations _ r := by
  have := ((recognized _).mp hp).2
  exact ⟨hp.diagonal.2.2.pull t,stable_refl s t⟩

end Universe
end RSTT.Triangulated
