import NormalizedYoneda.Label

/-! Before calibration, choose an equivalence over the whole product.
It is enough to have some such map with a homotopy inverse over the base. -/
open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories HigherToposTheory
open scoped Simplicial
namespace RSTT.NormalizedYoneda
open TwistedTransfer TwistedTransfer.Laws RSTT.Simplicial Corepresentation
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
open SSet HigherToposTheory.WeakExponentialLimit RSTT.Simplicial.SpaceBridge
open NaturalYoneda (P small up eval)
variable (A : SSet.{u})

open NaturalYoneda (lower rightDiagram)
abbrev t := up.map (opFunctor.map (J A)) ▷ up.obj (P A)
abbrev smallBase := (opFunctor.map (J A) ▷ P A) ≫ pack (P A)
abbrev full := (Over.pullback (smallBase A)).obj (Over.mk (twisted (P A)))

private def fullIso :
    (Over.post up).obj (full A) ≅ (Over.pullback (lower A)).obj
      ((Over.pullback (t A)).obj (familyOver (P A))) := by
  let : PreservesFiniteLimits up.{u} := liftLimits
  let U := Over.mk (up.map (twisted (P A)))
  have h := IsPullback.map up (IsPullback.of_hasPullback (twisted (P A)) (smallBase A))
  have k : up.map (smallBase A) = lower A ≫ t A ≫ TwistedTransfer.input (P A) := by
    unfold smallBase NaturalYoneda.lower t TwistedTransfer.input
    rw [Functor.LaxMonoidal.μ_natural_left_assoc, IsIso.inv_hom_id_assoc, Functor.map_comp]
  let e : (Over.post up).obj (full A) ≅ (Over.pullback (up.map (smallBase A))).obj U :=
    Over.isoMk h.isoPullback h.isoPullback_hom_snd
  exact e ≪≫ eqToIso (congrArg (fun j => (Over.pullback j).obj U) k) ≪≫
    (Over.pullbackComp (lower A) (t A ≫ TwistedTransfer.input (P A))).app U ≪≫
    (Over.pullback (lower A)).mapIso ((Over.pullbackComp (t A) (TwistedTransfer.input (P A))).app U)

theorem printed [A.Quasicategory] : Rel (full A) (spec (eval A)) := by
  let : (P A).Quasicategory := functorSimplicialSet_quasicategory _ _
  have h := (TwistedTransfer.realizes (P A)).trans (genericFamilyAt (homCode (P A)))
  have r : AreHomotopic (t A ≫ TwistedTransfer.hom (P A)) (rightDiagram A) := by
    let k := (pre (up.map (opFunctor.map (J A)))).app spaces.{u+1}
    have e : AreHomotopic (TwistedTransfer.yoneda (P A) ≫ k)
        (presheavesValueLift (small A)) :=
      (AreHomotopic.comp_right k (natural (P A))).trans (areHomotopic_presheafYonedaRestriction A)
    have w := NaturalYoneda.uncurried e
    unfold k at w
    rw [uncurry_pre_app, TwistedTransfer.yoneda, uncurry_curry, NaturalYoneda.byValues_uncurry] at w
    exact w
  have u := (h.change (t A)).trans
    ((Rel.iso ((Over.pullbackComp (t A) (TwistedTransfer.hom (P A))).app
      (Over.mk pointedSpacesProjection)).symm).trans
      (Rel.of_zigzag (pointedSpacesPullback_zigzag_of_areHomotopic r)))
  exact Rel.down ((Rel.iso (fullIso A)).trans
    ((u.change (lower A)).trans (.iso (NaturalYoneda.evaluationIso A).symm)))

abbrev split : (W A).op ⟶ (small A).op ⊗ P A :=
  CartesianMonoidalCategory.lift (opFunctor.map (prod.fst : W A ⟶ small A))
    (opFunctor.map (prod.snd : W A ⟶ (P A).op) ≫ (opFunctorCompOpFunctorIso.app (P A)).hom)

theorem split_base : split A ≫ smallBase A = opFunctor.map (pair (J A)) := by
  apply (cancel_mono (Limits.prodComparison SSet.opFunctor (P A) (P A).op)).mp
  apply prod.hom_ext <;> simp [smallBase,pack,pair,split,← CategoryTheory.Functor.map_comp]

theorem split_value : split A ≫ eval A =
    opFunctor.map (R A) ≫ (opFunctorCompOpFunctorIso.app spaces).hom := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  rfl


end
end RSTT.NormalizedYoneda
