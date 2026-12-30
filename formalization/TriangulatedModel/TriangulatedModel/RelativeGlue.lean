import TriangulatedModel.RelativeTransfer

/-!
# Mapping out of a union with a varying base

First handle a fibration. Choose a lift on one piece and then lift
on the other piece with the whole intersection prescribed. This
uses the relative mapping comparison. A graph factorization removes
the fibration hypothesis while retaining fibrancy over the base.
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

namespace Simplicial.Relative
open MonoidalCategory MonoidalClosed
variable {X Y B U V : Cubes.{u}} (k : U ⟶ V) (p : X ⟶ B)

variable {C D : Cubes.{u}} {a : U ⟶ V} {b : U ⟶ C} {r : V ⟶ D} {s : C ⟶ D}
    (h : IsPushout a b r s) [Mono b]

theorem small_test [Mono k] [Fibration p]
    (hU : WeakEquivalence ((mapping U).map p)) (hV : WeakEquivalence ((mapping V).map p)) :
    trivialFibrations _ (test k p) := by
  have := mapping_fibration U p
  have : WeakEquivalence (second k p) := ((mem_trivialFibrations_iff _).mp
    ((trivialFibrations _).of_isPullback (IsPullback.of_hasPullback _ _)
      (mem_trivialFibrations ((mapping U).map p)))).2
  exact (mem_trivialFibrations_iff _).mpr
    ⟨fibration k p,weakEquivalence_of_postcomp_of_fac (test_second k p)⟩

include h in
theorem glue_fib [Fibration p]
    (hU : WeakEquivalence ((mapping U).map p)) (hV : WeakEquivalence ((mapping V).map p))
    (hC : WeakEquivalence ((mapping C).map p)) :
    trivialFibrations _ ((mapping D).map p) := by
  rw [← cofibrations_rlp]
  intro K L i hi
  constructor
  intro t u sq
  have := (cofibration_iff _).mpr hi
  have := mapping_fibration V p
  let l : CommSq (t ≫ along r X) i ((mapping V).map p) (u ≫ along r B) :=
    ⟨by rw [Category.assoc,square,← Category.assoc,sq.w,Category.assoc]⟩
  let m := pullback.lift (l.lift ≫ along a X) (u ≫ along s B)
    (show (l.lift ≫ along a X) ≫ (mapping U).map p = (u ≫ along s B) ≫ along b B by
      rw [Category.assoc,square,← Category.assoc,l.fac_right,Category.assoc,(pull h B).w,
        Category.assoc])
  have ml : m ≫ first b p = l.lift ≫ along a X := pullback.lift_fst _ _ _
  have mr : m ≫ second b p = u ≫ along s B := pullback.lift_snd _ _ _
  have := MorphismProperty.hasLiftingProperty_of_wfs _ _ hi (small_test b p hU hC)
  let n : CommSq (t ≫ along s X) i (test b p) m := by
    constructor
    apply pullback.hom_ext
    · change _ ≫ first b p = _ ≫ first b p
      rw [Category.assoc,test_first,Category.assoc i,ml,← Category.assoc i,l.fac_left,
        Category.assoc t,Category.assoc t,(pull h X).w]
    · change _ ≫ second b p = _ ≫ second b p
      rw [Category.assoc,test_second,Category.assoc i,mr,Category.assoc t,square,
        ← Category.assoc,sq.w,Category.assoc]
  have same : l.lift ≫ along a X = n.lift ≫ along b X := by
    refine ml.symm.trans ((congrArg (· ≫ first b p) n.fac_right.symm).trans ?_)
    rw [Category.assoc,test_first]
  have np : n.lift ≫ (mapping C).map p = u ≫ along s B := by
    refine Eq.symm (mr.symm.trans ((congrArg (· ≫ second b p) n.fac_right.symm).trans ?_))
    rw [Category.assoc,test_second]
  let z := (pull h X).lift l.lift n.lift same
  have zl : z ≫ along r X = l.lift := (pull h X).lift_fst _ _ _
  have zr : z ≫ along s X = n.lift := (pull h X).lift_snd _ _ _
  refine CommSq.HasLift.mk' ⟨z,?_,?_⟩
  · apply (pull h X).hom_ext
    · rw [Category.assoc,zl,l.fac_left]
    · rw [Category.assoc,zr,n.fac_left]
  · apply (pull h B).hom_ext
    · rw [Category.assoc,← square,← Category.assoc,zl,l.fac_right]
    · rw [Category.assoc,← square,← Category.assoc,zr,np]

variable {p} {q : Y ⟶ B} {f : X ⟶ Y} (w : f ≫ q = p)
    [Fibration p] [Fibration q]

include w h in
theorem glue (hU : WeakEquivalence ((mapping U).map f))
    (hV : WeakEquivalence ((mapping V).map f))
    (hC : WeakEquivalence ((mapping C).map f)) :
    WeakEquivalence ((mapping D).map f) := by
  let F := MorphismProperty.factorizationData (trivialCofibrations _) (fibrations _) f
  have := ((mem_trivialCofibrations_iff _).mp F.hi).2
  have := (fibration_iff _).mpr F.hp
  have i (T : Cubes.{u}) : WeakEquivalence ((mapping T).map F.i) :=
    map_weak (show F.i ≫ F.p ≫ q = p by rw [← Category.assoc,F.fac,w]) T
  have compare (T : Cubes.{u}) :
      WeakEquivalence ((mapping T).map f) ↔ WeakEquivalence ((mapping T).map F.p) := by
    have := i T
    conv_lhs => rw [← F.fac,Functor.map_comp]
    rw [weakEquivalence_precomp_iff]
  exact (compare D).mpr (((mem_trivialFibrations_iff _).mp
    (glue_fib F.p h ((compare U).mp hU) ((compare V).mp hV) ((compare C).mp hC))).2)

end Simplicial.Relative
end RSTT.Triangulated
