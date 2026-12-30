import Reedy.Prism
import Reedy.Cancel

/-!
# Detecting acyclicity of a horizontal Leibniz cotensor

The associator calculation follows the construction in HCFP
ReedyLeibnizCotensor (add9228c), whose auxiliary isomorphism is private.
Use it in both directions and for arbitrary bisimplicial maps.
-/
open CategoryTheory Limits MonoidalCategory Opposite MorphismProperty
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces

namespace RSTT.Simplicial.Transfer.Reedy
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

open MonoidalClosed

private abbrev box {A B C D : SSet.{u}} (i : A ⟶ B) (j : C ⟶ D) :=
  Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j

private def comparison {A B C D : SSet.{u}} (i : A ⟶ B) (j : C ⟶ D) :
    Arrow.mk (verticallyDiscrete.map (box i j).ι) ≅
      Arrow.mk (verticallyDiscrete.map i) □ Arrow.mk (verticallyDiscrete.map j) := by
  let F := verticallyDiscrete.{u}
  let _ : PreservesColimits F := verticallyDiscreteAdjRowZero.leftAdjoint_preservesColimits
  let t := F.map_isPushout (box i j).isPushout
  let s := Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u})
    (F.map i) (F.map j)
  let e := t.isoIsPushout _ _ s.isPushout
  refine Arrow.isoMk e (CategoryTheory.Iso.refl _) ?_
  change e.hom ≫ s.ι = F.map (box i j).ι ≫ 𝟙 _
  rw [Category.comp_id]
  apply t.hom_ext
  · rw [← Category.assoc, IsPushout.inl_isoIsPushout_hom, s.inl_ι, ← F.map_comp,
      Functor.PushoutObjObj.inl_ι]
    rfl
  · rw [← Category.assoc, IsPushout.inr_isoIsPushout_hom, s.inr_ι, ← F.map_comp,
      Functor.PushoutObjObj.inr_ι]
    rfl

private abbrev exterior {A B C D : SSet.{u}} (h : A ⟶ B) (j : C ⟶ D) :=
  Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct h j

private def assoc {K L A B C D : SSet.{u}} (i : K ⟶ L) (h : A ⟶ B) (j : C ⟶ D) :
    Arrow.mk (Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u})
      (verticallyDiscrete.map i) (exterior h j).ι).ι ≅
    Arrow.mk (exterior (box i h).ι j).ι := by
  let a := Arrow.mk (verticallyDiscrete.map i)
  let b := Arrow.mk (verticallyDiscrete.map h)
  let c := Arrow.mk (horizontalColumnFunctors.flip.map (verticallyDiscrete.map j))
  change (a □ (b □ c)) ≅ Arrow.mk (verticallyDiscrete.map (box i h).ι) □ c
  exact (MonoidalCategory.Arrow.PushoutProduct.associator a b c).symm ≪≫
    ((MonoidalCategory.Arrow.pushoutProduct.mapIso (comparison i h).symm).app c)

variable {E A : BisimplicialSet.{u}} {p : E ⟶ A} {K L : SSet.{u}} {i : K ⟶ L}

theorem corner_test (s : internalHom.PullbackObjObj (verticallyDiscrete.map i) p) :
    IsReedyTrivialFibration s.π ↔ ∀ ⦃U V : SSet.{u}⦄ (h : U ⟶ V) [Mono h],
      Good p (box i h).ι := by
  rw [isReedyTrivialFibration_iff_relativeHorizontalRestriction_mono]
  have e {U V C D : SSet.{u}} (h : U ⟶ V) (j : C ⟶ D) :
      HasLiftingProperty j (relativeHorizontalRestriction s.π h) ↔
      HasLiftingProperty j (relativeHorizontalRestriction p (box i h).ι) := by
    rw [relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct,
      relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct]
    exact (internalHomAdjunction₂.hasLiftingProperty_iff
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u})
        (verticallyDiscrete.map i) (exterior h j).ι) s).symm.trans
          (HasLiftingProperty.iff_of_arrow_iso_left (assoc i h j) p)
  exact ⟨fun t _ _ h _ _ _ j hj => (e h j).mp (t h j hj),
    fun t _ _ h _ _ _ j hj => (e h j).mpr (t h j hj)⟩

theorem initial_tests (s : internalHom.PullbackObjObj (verticallyDiscrete.map endpoint) p)
    (hs : IsReedyTrivialFibration s.π) (n : ℕ) : Good p (horizontalInitialVertex n) := by
  obtain ⟨Q,e⟩ := good_llp p
  rw [e]
  intro X Y f hf
  have hm : Mono (horizontalInitialVertex.{u} n) :=
    ⟨by
      intro Z f g _
      apply SSet.hom_ext; rintro ⟨⟨m⟩⟩
      apply ConcreteCategory.hom_ext; intro z; apply SSet.stdSimplex.ext; intro k
      exact (show ∀ x y : Fin 1, x = y by decide) _ _⟩
  have b := (corner_test s).mp hs (horizontalInitialVertex n)
  rw [e] at b
  exact startTest f n (box endpoint (horizontalInitialVertex n)) (b f hf)

open LeanFormalizations.Quasicategories in
theorem trivial_of_leftHorns
    (s : internalHom.PullbackObjObj (verticallyDiscrete.map endpoint) p)
    (hs : ∀ (n : ℕ) (j : Fin (n+2)), j < Fin.last (n+1) →
      Good p (SSet.horn (n+1) j).ι) : IsReedyTrivialFibration s.π := by
  obtain ⟨Q,e⟩ := good_llp p
  apply (corner_test s).mpr
  intro U V h hm
  rw [e]
  intro X Y f hf
  have hl : leftFibrations f := by
    rintro _ _ _ ⟨j,hj⟩
    have t := hs _ j hj
    rw [e] at t
    exact t f hf
  let t := Functor.PullbackObjObj.ofHasPullback internalHom endpoint f
  exact (internalHomAdjunction₂.hasLiftingProperty_iff (box endpoint h) t).mpr
    (rlp_monomorphisms_internalHomComparison_of_leftAnodyne leftAnodyneExtensions_initialEndpoint hl t h hm)

end
end RSTT.Simplicial.Transfer.Reedy
