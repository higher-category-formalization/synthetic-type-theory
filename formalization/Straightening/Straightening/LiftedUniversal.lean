import Straightening.LiftedEvaluation
import HigherToposTheory.Chapter3.UniversalRightFibrationAmbient

/-!
# Comparison with the ambient universal projection

Before any choice of a projective representative the comparison is a
slice isomorphism. The label must encode the entire enriched action.
-/

open CategoryTheory CategoryTheory.Limits SSet HigherToposTheory
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Straightening.Lifted

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} {S : SSet.{u}}
  {P : MarkedSimplicialPresheafDiagram B} {j : coherentYonedaLift B ⟶ ambientOppositeQuasicategories.{u}}
  (φ : coherentRealization.obj S ⟶ B)

def code (i : coherentYonedaLift B ⟶ ambientOppositeQuasicategories.{u}) :
    U.obj S ⟶ ambientOppositeCatInfinity.{u} :=
  U.map (coherentRealizationAdjunction.homEquiv _ _ φ) ≫
    (coherentYonedaLiftNerveIso B).hom ≫ simplicialNerveFunctor.map i

private theorem square : coherentRealization.map (code φ j) ≫
    coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories = label φ ≫ j := by
  apply (coherentRealizationAdjunction.homEquiv _ ambientOppositeQuasicategories).injective
  rw [← coherentRealizationAdjunction.homEquiv_counit _ _ (code φ j), Equiv.apply_symm_apply,
    coherentRealizationAdjunction.homEquiv_naturality_right, label,
    Equiv.apply_symm_apply, Category.assoc]
  rfl

def Evaluates.universalIso (h : Evaluates P j) :
    (Over.post U).obj ((coherentUnstraighteningFunctor φ).obj P.diagram) ≅
      Over.mk (pullback.snd ambientUniversalProjection.hom (code φ j)) := by
  let e := (IsPullback.of_hasPullback ambientMarkedUniversalProjection.hom
    (MarkedSSet.sharp.map (code φ j))).map MarkedSSet.forget
  let cmp := (MarkedSSet.forgetOver (U.obj S)).mapIso
    ((coherentMarkedUnstraighteningPullbackIso _ j (label φ) _ (square φ)).app
      ambientMarkedEvaluation)
  exact unstraighteningIso φ P.diagram ≪≫
    (coherentUnstraighteningFunctor (label φ)).mapIso h.iso ≪≫
    cmp.symm ≪≫ Over.isoMk e.isoPullback e.isoPullback_hom_snd

end RSTT.Grothendieck.Straightening.Lifted
