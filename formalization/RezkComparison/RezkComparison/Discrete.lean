import RezkComparison.LeftTest

/-! A geometric counterpart of §10.10 for arbitrary Reedy fibrant
simplicial spaces. The hypothesis on the zero row uses the ordinary
homotopy category of the horizontal simplicial set. -/
open CategoryTheory CategoryTheory.Limits Opposite SSet
open LeanFormalizations.Quasicategories LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RSTT.RezkComparison
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

open MonoidalCategory MonoidalClosed MorphismProperty
open RSTT.Simplicial.Transfer.Reedy Ambient
open scoped SSet.modelCategoryQuillen

namespace Groupoidal

variable {W : BisimplicialSet.{u}}

theorem complete (hr : IsReedyFibrant W) (hd : DiscreteTest W) :
    IsCompleteSegalSpaceSpec W := by
  have hs := segal hr hd
  refine ⟨hs,(a24 hs).mp ?_⟩
  unfold FiniteComplete
  rw [← SSet.rlp_monomorphisms,Weight.source,horizontalRestriction_comp]
  exact (monomorphisms SSet).rlp.comp_mem _ _
    (edgeTest hs (rowKan hr hd)) (weight W Weight.src hd)

theorem edgeAmbient (hc : IsCompleteSegalSpaceSpec W) (hz : (rowZero.obj W).KanComplex) :
    IsReedyTrivialFibration (restrict W Weight.edge) := by
  apply (criterion W _).mpr
  intro U V h hm A B j hj
  let X := column W B
  let Y := column W A
  let : X.KanComplex := columnKan hc.1 hz B
  let : Y.Quasicategory := quasicategory_transposeHorizontalWeightedLimit_of_isSegalSpace hc.1 _
  let p := horizontalRestriction (transposeSimplicialSpace W) j
  have hp := ((isCompleteSegalSpaceSpec_iff_transpose_isofibrations W).mp hc).2 j
  let c := Functor.PullbackObjObj.ofHasPullback internalHom h p
  have hπ := (quasicategoryIsofibrations_iff _).mp (quasicategoryIsofibrations_leibnizCotensor hp c)
  have he : quasicategoryIsofibrations ((ihom U).map p) :=
    quasicategoryIsofibrations_leibnizCotensor hp
      (Functor.PullbackObjObj.ofIsInitial internalHom (initial.to U) p initialIsInitial)
  let : Quasicategory ((internalHom.obj (op V)).obj Y) := inferInstanceAs ((ihom V).obj Y).Quasicategory
  let : Quasicategory c.pt := (quasicategory_and_isofibration_of_isPullback c.isPullback he).1
  let : KanComplex ((internalHom.obj (op V)).obj X) := inferInstanceAs ((ihom V).obj X).KanComplex
  let : InnerFibration c.π := hπ.1
  apply (HasLiftingProperty.iff_of_arrow_iso_left
    (MonoidalCategory.Arrow.PushoutProduct.braiding (Arrow.mk Weight.edge) (Arrow.mk h)) p).mpr
  exact (internalHomAdjunction₂.hasLiftingProperty_iff (box h Weight.edge) c).mpr (liftEdge c.π)

theorem cancel {A B C : BisimplicialSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : IsReedyTrivialFibration f) (hfg : IsReedyTrivialFibration (f ≫ g)) :
    IsReedyTrivialFibration g := by
  rw [isReedyTrivialFibration_iff_rlp_monomorphisms] at hf hfg ⊢
  intro U V h hm
  constructor
  intro a b sq
  have q : CommSq (initial.to A) (initial.to U) f a := ⟨initialIsInitial.hom_ext _ _⟩
  obtain ⟨k⟩ := ((hf (initial.to U) inferInstance).sq_hasLift q).exists_lift
  have q' : CommSq k.l h (f ≫ g) b := ⟨by rw [← Category.assoc,k.fac_right,sq.w]⟩
  obtain ⟨l⟩ := ((hfg h hm).sq_hasLift q').exists_lift
  exact CommSq.HasLift.mk' ⟨l.l ≫ f,by rw [← Category.assoc,l.fac_left,k.fac_right],
    by rw [Category.assoc,l.fac_right]⟩

theorem discrete (hc : IsCompleteSegalSpaceSpec W) (hz : (rowZero.obj W).KanComplex) :
    DiscreteTest W := by
  have t := (finite_source hc.1).mp hc.2
  apply cancel (edgeAmbient hc hz)
  change IsReedyTrivialFibration ((internalHom.map (verticallyDiscrete.map Weight.edge).op ≫
    internalHom.map (verticallyDiscrete.map Weight.src).op).app W)
  rw [← Functor.map_comp,← op_comp,← Functor.map_comp]
  exact t

/-- Geometric §10.10. Discreteness is the ambient initial-endpoint
test. The groupoid condition is imposed only on the zero row. -/
theorem theorem1010 (hr : IsReedyFibrant W) :
    DiscreteTest W ↔ IsCompleteSegalSpaceSpec W ∧
      IsGroupoid (rowZero.obj W).HomotopyCategory := by
  have e := kanComplex_iff_quasicategory_and_isGroupoid (rowZero.obj W)
  constructor
  · intro hd
    exact ⟨complete hr hd,(e.mp (rowKan hr hd)).2⟩
  · rintro ⟨hc,hg⟩
    have hq := quasicategory_transposeHorizontalWeightedLimit_of_isSegalSpace hc.1 Δ[0]
    let f := (horizontalWeightedLimitStdSimplex (transposeSimplicialSpace W) 0).inv
    let : InnerFibration f := (innerFibration_iff f).mpr (innerFibrations.of_isIso f)
    exact discrete hc (e.mpr ⟨quasicategory_of_innerFibration f,hg⟩)

end Groupoidal

end
end RSTT.RezkComparison
