import TriangulatedModel.FamilyInternal

/-!
# Relative localization at simplicial equivalences

A local fibration lifts against every mono whose restriction to the
simplicial shapes is an objectwise weak equivalence. This criterion
is enriched over cubical spaces. The relative lifting comparison
is a trivial fibration in the original injective model.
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


open MonoidalCategory MonoidalClosed
namespace Reflect
variable {X Y E B : Cubes.{u}} (k : X ⟶ Y) (p : E ⟶ B)

theorem restriction_mono [Mono k] : Mono (restrict.map k) :=
  (NatTrans.mono_iff_mono_app _).mpr
    (fun d => (NatTrans.mono_iff_mono_app _).mp ‹Mono k› (Shape.incl.op.obj d))

theorem mixed_mono {A D : Cubes.{u}} {j : A ⟶ D} [hi : Mono k] [hj : Mono j]
    (P : (curriedTensor Cubes.{u}).PushoutObjObj k j) : Mono P.ι := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  exact (SSet.modelCategoryQuillen.cofibration_iff _).mp
    (kanQuillen_cartesian_pushoutProduct (row P d)
      ((SSet.modelCategoryQuillen.cofibration_iff _).mpr ((NatTrans.mono_iff_mono_app _).mp hi d))
      ((SSet.modelCategoryQuillen.cofibration_iff _).mpr ((NatTrans.mono_iff_mono_app _).mp hj d))).1

variable [Mono k] [WeakEquivalence (restrict.map k)] [Fibration p]

theorem family_lifts : HasLiftingProperty k (family p).hom := by
  have := restriction_mono k
  have := Chain.restrict_fib p
  have l : HasLiftingProperty k (L.map p) :=
    (inclusion.hasLiftingProperty_iff k (restrict.map p)).mp
      (MorphismProperty.hasLiftingProperty_of_wfs _ _
        ((mem_trivialCofibrations_iff _).mpr ⟨(cof_iff _).mpr inferInstance,inferInstance⟩)
        (mem_fibrations _))
  constructor
  intro a b s
  have sq : CommSq (a ≫ toTotal p) k (L.map p) (b ≫ η.app B) :=
    ⟨by rw [Category.assoc,(square p).w,← Category.assoc,s.w,Category.assoc]⟩
  refine CommSq.HasLift.mk' ⟨(square p).lift sq.lift b sq.fac_right,?_,(square p).lift_snd _ _ _⟩
  apply (square p).hom_ext
  · rw [Category.assoc,(square p).lift_fst,sq.fac_left]
  · rw [Category.assoc,(square p).lift_snd,s.w]

theorem lifts (h : Local p) : HasLiftingProperty k p := by
  let F := MorphismProperty.factorizationData (trivialCofibrations _) (fibrations _)
    (unit p).left
  have := ((mem_trivialCofibrations_iff _).mp F.hi).2
  have : WeakEquivalence (unit p).left := h
  have : WeakEquivalence F.p := weakEquivalence_of_precomp_of_fac F.fac
  have := (fibration_iff _).mpr F.hp
  have := (cof_iff k).mpr inferInstance
  have l : HasLiftingProperty F.i p :=
    MorphismProperty.hasLiftingProperty_of_wfs _ _ F.hi (mem_fibrations p)
  have t : CommSq (𝟙 E) F.i p (F.p ≫ (family p).hom) :=
    ⟨by rw [Category.id_comp,← Category.assoc,F.fac,unit_first]⟩
  have := family_lifts k p
  constructor
  intro a b s
  have m : CommSq (a ≫ (unit p).left) k (family p).hom b :=
    ⟨by rw [Category.assoc,unit_first,s.w]⟩
  have n : CommSq (a ≫ F.i) k F.p m.lift :=
    ⟨by rw [Category.assoc,F.fac,m.fac_left]⟩
  refine CommSq.HasLift.mk' ⟨n.lift ≫ t.lift,?_,?_⟩
  · rw [← Category.assoc,n.fac_left,Category.assoc,t.fac_left,Category.comp_id]
  · rw [Category.assoc,t.fac_right,← Category.assoc,n.fac_right,m.fac_right]

/-- The local fibration class in the original category of displays. -/
def LocalFibration : Prop :=
  ∀ ⦃U V : Cubes.{u}⦄ (i : U ⟶ V) [Mono i] [WeakEquivalence (restrict.map i)],
    HasLiftingProperty i p

omit [Fibration p] in
theorem enriched_of_lifts (h : LocalFibration p) (P : internalHom.PullbackObjObj k p) :
    trivialFibrations _ P.π := by
  rw [← cofibrations_rlp]
  intro K M j hj
  have := (cof_iff _).mp ((cofibration_iff _).mpr hj)
  let Q := Functor.PushoutObjObj.ofHasPushout (curriedTensor Cubes.{u}) k j
  have := mixed_mono k Q
  have := restriction_mono k
  have := restriction_mono j
  have : WeakEquivalence (restrict.map Q.ι) :=
    ((mem_trivialCofibrations_iff _).mp (mixed (Simplicial.restricted Q))).2
  exact (ParametrizedAdjunction.hasLiftingProperty_iff internalHomAdjunction₂ Q P).mp
    (h Q.ι)

theorem enriched (h : Local p) (P : internalHom.PullbackObjObj k p) :
    trivialFibrations _ P.π :=
  enriched_of_lifts k p (fun _ _ i _ _ => lifts i p h) P

end Reflect
end RSTT.Triangulated
