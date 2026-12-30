import NormalizedYoneda.Unnormalized

/-! Change the orientation of the product once, before fixing either vertex. -/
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


def firstIso : (overOpFunctor (W A)).obj (T A) ≅ (Over.pullback (split A)).obj (full A) := by
  let : SSet.opFunctor.{u+1}.IsEquivalence := opEquivalence.isEquivalence_functor
  let h := (IsPullback.of_hasPullback (twistedArrowProjection (P A)) (pair (J A))).map opFunctor
  let e : (overOpFunctor (W A)).obj (T A) ≅
      (Over.pullback (opFunctor.map (pair (J A)))).obj (Over.mk (twisted (P A))) :=
    Over.isoMk h.isoPullback h.isoPullback_hom_snd
  exact e ≪≫ eqToIso (congrArg (fun b => (Over.pullback b).obj
      (Over.mk (twisted (P A)))) (split_base A).symm) ≪≫
    (Over.pullbackComp (split A) (smallBase A)).app _

theorem display : IsPullback
      (opFunctor.map (out A) ≫ (opFunctorCompOpFunctorIso.app _).hom)
      (opFunctor.map (D A).hom) pointedSpacesProjection (split A ≫ eval A) := by
  let : SSet.opFunctor.{u+1}.IsEquivalence := opEquivalence.isEquivalence_functor
  let h := (IsPullback.of_hasPullback (opFunctor.map pointedSpacesProjection) (R A)).map opFunctor
  refine h.of_iso (Iso.refl _) (opFunctorCompOpFunctorIso.app _)
      (Iso.refl _) (opFunctorCompOpFunctorIso.app _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom,Category.id_comp]
  · simp
  · exact opFunctorCompOpFunctorIso.hom.naturality _
  · rw [Iso.refl_hom,Category.id_comp,split_value]

def secondIso : (overOpFunctor (W A)).obj (D A) ≅
    (Over.pullback (split A)).obj (spec (eval A)) := by
  have p := display A
  let e : (overOpFunctor (W A)).obj (D A) ≅ spec (split A ≫ eval A) :=
    Over.isoMk p.isoPullback p.isoPullback_hom_snd
  exact e ≪≫ (Over.pullbackComp (split A) (eval A)).app (Over.mk pointedSpacesProjection)

private theorem invert {B : SSet.{u}} {F G : Over B}
    (hF : rightFibrations F.hom) (hG : rightFibrations G.hom)
    (h : Rel ((overOpFunctor B).obj F) ((overOpFunctor B).obj G)) :
    ∃ m : F ⟶ G, HasSimplicialHomotopyInverseOver m := by
  obtain ⟨f,hf⟩ := h
  let : SSet.opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  let O := opFunctor.{u}
  have p : leftFibrations ((overOpFunctor B).obj F).hom := (rightFibrations_iff_op_leftFibrations _).1 hF
  have q : leftFibrations ((overOpFunctor B).obj G).hom := (rightFibrations_iff_op_leftFibrations _).1 hG
  let b := O.preimage f.left
  have e : O.map b = f.left := O.map_preimage _
  have w : b ≫ G.hom = F.hom := by
    apply O.map_injective
    rw [CategoryTheory.Functor.map_comp,e]
    exact f.w
  let m : F ⟶ G := Over.homMk b w
  have k : (overOpFunctor B).map m = f := by
    apply Over.OverMorphism.ext
    exact e
  refine ⟨m,((rightFibrationPointwiseEquivalence_tfae m hF hG).out 1 2).mp
    (rightFibrationPointwiseEquivalence_of_contravariantHEquivalences m hF hG
      ((contravariantHEquivalences_iff m).2 ?_))⟩
  rw [k]
  exact (covariantHEquivalences_iff_geometric_vertexFibres f p q).2 fun v => hf v

theorem uncorrected [A.Quasicategory] : ∃ m : T A ⟶ D A, HasSimplicialHomotopyInverseOver m := by
  let : (P A).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact invert (family_right (J A)) (D_right A)
    ((Rel.iso (firstIso A)).trans (((printed A).change (split A)).trans (.iso (secondIso A).symm)))


end
end RSTT.NormalizedYoneda
