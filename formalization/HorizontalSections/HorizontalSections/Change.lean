import HorizontalSections.Evaluation

/-! Strict restriction under changes of presentation. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.HorizontalSections
open YonedaBridge
open ReedySliceRestriction
open CartesianMonoidalCategory MonoidalClosed
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500
open Simplicial.SpaceBridge Simplicial.Split Simplicial.Split.Representable
variable {D T K E B : SSet.{u}}

theorem reindex (p : E ⟶ B) (r : D ⟶ B) (i : T ⟶ D) [IsIso i] :
    IsIso (sectionSpaceRestriction i p r) := by
  apply isIso_of_yoneda_map_bijective
  intro Z
  constructor
  · intro a b e
    have h := congrArg (fun t => (sectionSpaceHomEquiv _ _ Z t).val) e
    dsimp only at h
    rw [restriction_run,restriction_run] at h
    exact (sectionSpaceHomEquiv _ _ _).injective (Subtype.ext ((cancel_epi (i ▷ Z)).mp h))
  · intro s
    let k := sectionSpaceHomEquiv p (i ≫ r) Z s
    let f : D ⊗ Z ⟶ E := inv i ▷ Z ≫ k.val
    have hf : f ≫ p = fst _ _ ≫ r := by
      rw [show f = _ from rfl,Category.assoc,k.property,whiskerRight_fst_assoc,IsIso.inv_hom_id_assoc]
    refine ⟨(sectionSpaceHomEquiv _ _ _).symm ⟨f,hf⟩,?_⟩
    apply (sectionSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    dsimp only
    rw [restriction_run,Equiv.apply_symm_apply]
    change i ▷ Z ≫ inv i ▷ Z ≫ k.val = k.val
    rw [← comp_whiskerRight_assoc,IsIso.hom_inv_id,id_whiskerRight,Category.id_comp]

theorem earlier (p : E ⟶ B) (r : D ⟶ B) (i : T ⟶ D) [IsIso i] (j : K ⟶ T) :
    W (sectionSpaceRestriction j p (i ≫ r)) ↔ W (sectionSpaceRestriction (j ≫ i) p r) := by
  have e : sectionSpaceRestriction (j ≫ i) p r =
      sectionSpaceRestriction i p r ≫ sectionSpaceRestriction j p (i ≫ r) := by
    apply (sectionSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    refine Eq.trans ?_ (restriction_run p (i ≫ r) j (sectionSpaceRestriction i p r)).symm
    have a := restriction_run p r i (𝟙 _)
    have b := restriction_run p r (j ≫ i) (𝟙 _)
    rw [Category.id_comp] at a b
    rw [a,← comp_whiskerRight_assoc]
    exact b
  have := reindex p r i
  rw [e]
  let w := simplicialGeometricWeakEquivalences.{u}
  exact ⟨w.comp_mem _ _ (w.of_isIso _),w.of_precomp _ _ (w.of_isIso _)⟩

abbrev pin (x : D _⦋0⦌) := (SSet.const (X := Δ[0]) x)

def changeBase (e : D ≅ B) (x : D _⦋0⦌) :
    joinExtensions (pin x) ≅ joinExtensions (pin (e.hom.app _ x)) :=
  Functor.isoWhiskerLeft (SSet.stdSimplex ⋙ LeanFormalizations.Quasicategories.simplicialJoinUnderLeft (Δ[0] : SSet.{u})).op
    (yoneda.mapIso (Under.isoMk (f := Under.mk (pin x)) (g := Under.mk (pin (e.hom.app _ x)))
      e (SSet.const_comp _ _)))

theorem proj (e : D ≅ B) (x : D _⦋0⦌) :
    (changeBase e x).hom ≫ joinExtensionsProjection _ = joinExtensionsProjection _ ≫ e.hom := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro y
  change SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) (SSet.stdSimplex.obj n.unop) ≫ (joinExtensionsSimplexEquiv (pin x) n.unop y).val ≫ e.hom) = _
  rw [← Category.assoc,SSet.yonedaEquiv_comp]
  rfl

theorem ident (e : D ≅ B) (x : D _⦋0⦌) :
    pin (pointUndercategoryIdentity x) ≫ (changeBase e x).hom =
      pin (pointUndercategoryIdentity (e.hom.app _ x)) := by
  unfold pin
  rw [SSet.const_comp]
  apply congrArg (SSet.const (X := Δ[0]))
  apply (joinExtensionsSimplexEquiv _ _).injective
  exact Subtype.ext (SSet.const_comp x e.hom)

end
end RSTT.HorizontalSections
