import TriangulatedModel.SpecTerm

/-!
# Relative mapping spaces for a comparison cover

The pullback records a value on the cover and a base map on the
whole context. Its comparison map is a Kan fibration. A weak
equivalence over the base induces an equivalence on mapping spaces,
without fibrancy of the base.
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

abbrev target := pullback ((mapping U).map p) (along k B)
abbrev first := pullback.fst ((mapping U).map p) (along k B)
abbrev second := pullback.snd ((mapping U).map p) (along k B)

def test : (mapping V).obj X ⟶ target k p :=
  pullback.lift (along k X) ((mapping V).map p) (square k p)

theorem test_first : test k p ≫ first k p = along k X := pullback.lift_fst _ _ _
theorem test_second : test k p ≫ second k p = (mapping V).map p := pullback.lift_snd _ _ _

theorem fibration [hk : Mono k] [Fibration p] : Fibration (test k p) := by
  let P := Functor.PullbackObjObj.ofHasPullback internalHom k p
  have h : Fibration P.π := by
    rw [fibration_iff,← trivialCofibrations_rlp]
    intro M N j hj
    obtain ⟨c,w⟩ := (mem_trivialCofibrations_iff _).mp hj
    let Q := Functor.PushoutObjObj.ofHasPushout (curriedTensor Cubes.{u}) k j
    exact (ParametrizedAdjunction.hasLiftingProperty_iff internalHomAdjunction₂ Q P).mp
      (MorphismProperty.hasLiftingProperty_of_wfs _ _
        (pushout_trivial hk ((cof_iff _).mp c) (.inr w) Q) (mem_fibrations p))
  let s := P.isPullback.map point
  have e : test k p = point.map P.π ≫ s.isoPullback.hom := by
    apply pullback.hom_ext
    · refine (test_first k p).trans (Eq.symm ?_)
      rw [Category.assoc]
      exact (congrArg (point.map P.π ≫ ·) s.isoPullback_hom_fst).trans
        ((point.map_comp _ _).symm.trans (congrArg point.map P.π_fst))
    · refine (test_second k p).trans (Eq.symm ?_)
      rw [Category.assoc]
      exact (congrArg (point.map P.π ≫ ·) s.isoPullback_hom_snd).trans
        ((point.map_comp _ _).symm.trans (congrArg point.map P.π_snd))
  have : Fibration (point.map P.π) := Rows.component _ h (op star)
  rw [e]
  infer_instance

theorem map_trivial (U : Cubes.{u}) (h : trivialFibrations _ p) :
    trivialFibrations _ ((mapping U).map p) := by
  rw [← cofibrations_rlp]
  intro M N i hi
  exact ((parameters U).hasLiftingProperty_iff _ _).mp
    (MorphismProperty.hasLiftingProperty_of_wfs _ _
      ((parameters_quillen U).map_cofibration _ hi) h)

variable {p} {q : Y ⟶ B} {f : X ⟶ Y} (w : f ≫ q = p)
    [Fibration p] [Fibration q]

include w in
theorem map_weak (U : Cubes.{u}) [WeakEquivalence f] :
    WeakEquivalence ((mapping U).map f) := by
  let g := pullback.lift (𝟙 X) f (show 𝟙 X ≫ p = f ≫ q by rw [w,Category.id_comp])
  let F := MorphismProperty.factorizationData (trivialCofibrations _) (fibrations _) g
  let m := F.p ≫ pullback.fst p q
  let n := F.p ≫ pullback.snd p q
  have hm : F.i ≫ m = 𝟙 X := by
    unfold m
    rw [← Category.assoc,F.fac]
    exact pullback.lift_fst _ _ _
  have hn : F.i ≫ n = f := by
    unfold n
    rw [← Category.assoc,F.fac]
    exact pullback.lift_snd _ _ _
  have := (mem_trivialCofibrations_iff _).mp F.hi |>.2
  have := (fibration_iff _).mpr F.hp
  have : Fibration (pullback.fst p q) :=
    (fibration_iff _).mpr ((fibrations _).of_isPullback
      (IsPullback.of_hasPullback p q).flip (mem_fibrations q))
  have : Fibration (pullback.snd p q) :=
    (fibration_iff _).mpr ((fibrations _).of_isPullback
      (IsPullback.of_hasPullback p q) (mem_fibrations p))
  have : WeakEquivalence m := weakEquivalence_of_precomp_of_fac hm
  have : WeakEquivalence n := weakEquivalence_of_precomp_of_fac hn
  have t (Z : Cubes.{u}) (s : F.Z ⟶ Z) [Fibration s] [WeakEquivalence s] :
      WeakEquivalence ((mapping U).map s) :=
    ((mem_trivialFibrations_iff _).mp (map_trivial _ U (mem_trivialFibrations s))).2
  have := t _ m
  have := t _ n
  have : WeakEquivalence ((mapping U).map F.i) := by
    rw [← weakEquivalence_postcomp_iff _ ((mapping U).map m),← Functor.map_comp,hm]
    infer_instance
  rw [← hn,Functor.map_comp]
  infer_instance

end Simplicial.Relative
end RSTT.Triangulated
