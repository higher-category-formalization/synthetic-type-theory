import TriangulatedModel.SpecTests
import TriangulatedModel.RowProducts

/-!
# The family of candidates satisfying every postcomposition test

The dependent product is taken over a raw flat variable. The
argument projection is only rowwise fibrant, which is sufficient
for the result to be an injective fibration. A good specialization
lifts through the projection of the product.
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

namespace Crisp.Spec
open Universe.Split
variable {K L : SSet.{u}} {A B C : Fam K}

theorem pi_fib {U V X : Cubes.{u}} (p : V ⟶ U) (q : X ⟶ V)
    (h : Universe.RowFib p) [Fibration q] : Fibration (Products.display p q) := by
  rw [fibration_iff,← trivialCofibrations_rlp]
  intro C D i hi
  constructor
  intro a x sq
  apply Products.extend p q sq
  intro g e
  let j : Over.mk (a ≫ Products.display p q) ⟶ Over.mk x := Over.homMk i sq.w.symm
  have w : trivialCofibrations _ (Products.argument p sq.w.symm) :=
    Context.RowProducts.preserves (Over.mk p) h j hi
  have := MorphismProperty.hasLiftingProperty_of_wfs _ _ w (mem_fibrations q)
  have t : CommSq g (Products.argument p sq.w.symm) q (pullback.snd x p) :=
    ⟨e.trans (pullback.lift_snd _ _ _).symm⟩
  exact ⟨t.lift,t.fac_left,t.fac_right⟩

variable (n : ℕ) (Y A : Fam K) {N : SSet.{u}}
    (d : N ⟶ (candidates n Y A).left) (D : Fam N)

abbrev rep := pull (projection n Y A d) Y
abbrev obj := pull (projection n Y A d) A

variable (S : Replacement (raw (maps D (rep n Y A d))))
    (T : Replacement (raw (tgt n D (obj n Y A d))))

abbrev check := test n D (rep n Y A d) (obj n Y A d) (candidate n Y A d) S T

abbrev satisfies : Fam (candidates n Y A).left :=
  Products.result (constant.map d) (check n Y A d D S T)

theorem satisfies_fib [hd : Fibration d] : Fibration (satisfies n Y A d D S T).hom := by
  have := test_fib n D (rep n Y A d) (obj n Y A d) (candidate n Y A d) S T
  exact pi_fib _ _ (fun _ => hd)

variable [Fibration Y.hom] [Fibration A.hom] [Fibration D.hom]
    {q : L ⟶ K} (g : Lift n Y A q)

theorem satisfies_good (h : Good (A := Y) g) :
    ∃ t : constant.obj L ⟶ (satisfies n Y A d D S T).left,
      t ≫ (satisfies n Y A d D S T).hom = constant.map (choose n Y A g).left := by
  let p := (choose n Y A g).left
  let r := pullback.snd p d
  have e := candidate_local n Y A d g
    (show r ≫ d = pullback.fst p d ≫ p from pullback.condition.symm) h
  have := pull_fib (projection n Y A d) Y
  have := pull_fib (projection n Y A d) A
  let : constant.{u}.IsRightAdjoint := colimConstAdj.isRightAdjoint
  let a := (IsPullback.of_hasPullback p d).map constant
  have u := invertible n D (rep n Y A d) (obj n Y A d) (candidate n Y A d) S T e
    a.isoPullback.inv (pullback.snd (constant.map p) (constant.map d)) a.isoPullback_inv_snd
  obtain ⟨w,l⟩ := u
  exact ⟨_,Products.abstraction_over (constant.map d) (check n Y A d D S T) (constant.map p) w l⟩

end Crisp.Spec
end RSTT.Triangulated
