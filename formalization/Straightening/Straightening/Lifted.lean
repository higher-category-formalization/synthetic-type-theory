module

public import HigherToposTheory.Chapter3.SmallLeftFibrationClassification
public import HigherToposTheory.Chapter2.RepresentableCoherentUnstraightening
import all HigherToposTheory.Chapter3.SmallLeftFibrationClassification
import all HigherToposTheory.Chapter5.RealizationSingularYoneda

/-!
# Raising the universe of unstraightening

Using the collage with a single apex lets us transport an arbitrary
presheaf, including ones with non-Kan values. The change of universes
is an isomorphism in the slice over the lifted base.
-/

public section

open CategoryTheory MonoidalCategory EnrichedCategory SSet HigherToposTheory
open HigherToposTheory.SimplicialPresheaf.Correspondence
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Straightening.Lifted

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} {S : SSet.{u}}

abbrev U := SSet.uliftFunctor.{u+1,u}

@[expose] def label (φ : coherentRealization.obj S ⟶ B) :
    coherentRealization.obj (U.obj S) ⟶ coherentYonedaLift B :=
  (coherentRealizationAdjunction.homEquiv _ _).symm
    (U.map (coherentRealizationAdjunction.homEquiv _ _ φ) ≫ (coherentYonedaLiftNerveIso B).hom)

def inclusionLift (P : SimplicialPresheafDiagram B) :
    coherentYonedaLift B ⟶ coherentYonedaLift (asSCat P.presheaf) :=
  liftMap (inclusion P.presheaf)

theorem label_comp (φ : coherentRealization.obj S ⟶ B) (P : SimplicialPresheafDiagram B) :
    label (φ ≫ inclusion P.presheaf) = label φ ≫ inclusionLift P := by
  apply (coherentRealizationAdjunction.homEquiv _ _).injective
  rw [coherentRealizationAdjunction.homEquiv_naturality_right, label,
    Equiv.apply_symm_apply, label, Equiv.apply_symm_apply,
    coherentRealizationAdjunction.homEquiv_naturality_right, Functor.map_comp,
    Category.assoc, Category.assoc, coherentYonedaLiftNerveIso_naturality]
  rfl

@[expose] def diagram (P : SimplicialPresheafDiagram B) :
    SimplicialPresheafDiagram (coherentYonedaLift B) :=
  ⟨enrichedHomPresheaf (inclusionLift P) (coherentYonedaLiftObject (apex P.presheaf))⟩

theorem value (P : SimplicialPresheafDiagram B) (x : B) :
    (diagram P).presheaf.value (coherentYonedaLiftObject x) = U.obj (P.presheaf.value x) := by
  rfl

theorem action (P : SimplicialPresheafDiagram B) (x y : B) :
    (diagram P).presheaf.action (coherentYonedaLiftObject x) (coherentYonedaLiftObject y) ≫
        eqToHom (value P x) =
      (coherentYonedaLiftObject x ⟶[SSet.{u+1}] coherentYonedaLiftObject y) ◁
        eqToHom (value P y) ≫ Functor.LaxMonoidal.μ U _ _ ≫ U.map (P.presheaf.action x y) := by
  unfold diagram
  dsimp only
  rw [enrichedHomPresheaf_action, eqToHom_refl, eqToHom_refl,
    Category.comp_id, whiskerLeft_id, Category.id_comp]
  change (U.map (𝟙 (x ⟶[SSet.{u}] y))) ▷ _ ≫ _ = _
  rw [U.map_id, id_whiskerRight, Category.id_comp]
  rfl

def unstraighteningIso (φ : coherentRealization.obj S ⟶ B) (P : SimplicialPresheafDiagram B) :
    (Over.post U).obj ((coherentUnstraighteningFunctor φ).obj P) ≅
      (coherentUnstraighteningFunctor (label φ)).obj (diagram P) := by
  let a : coherentYonedaLift (asSCat P.presheaf) := coherentYonedaLiftObject (apex P.presheaf)
  refine liftCoherentUnstraighteningIso (φ ≫ inclusion P.presheaf) (apex P.presheaf) ≪≫
    ?_ ≪≫ (coherentHomUnstraighteningIso (label φ) (inclusionLift P) a).symm
  exact eqToIso (congrArg (fun j ↦ coherentUnstraightening j a) (label_comp φ P))

end RSTT.Grothendieck.Straightening.Lifted
