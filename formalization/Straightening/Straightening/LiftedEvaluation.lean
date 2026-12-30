module

public import Straightening.Lifted
public import HigherToposTheory.Chapter4.CatInfinityMarkedModel
public import HigherToposTheory.Chapter3.MarkedDiagramProjectiveModel
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter4.CatInfinityMarkedModel
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison

/-!
# The raised sharp action

The inclusion of the sharp hom in the internal hom agrees with the
exponential comparison across universes. Thus restricting the ambient
evaluation along a sharp diagram recovers the action of its raised
collage presheaf on every simplex.
-/

public section

open CategoryTheory MonoidalCategory EnrichedCategory MonoidalClosed Opposite
  SSet HigherToposTheory
open HigherToposTheory.CatInfinityMarkedModel
open HigherToposTheory.MarkedSimplicialPresheafDiagram
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Straightening.Lifted

set_option backward.isDefEq.respectTransparency false
attribute [local instance] MarkedSSet.sharpOrdinaryEnrichment

variable {B : SmallSimplicialCategory.{u}}

private theorem braiding {X Y : SSet.{u}} :
    Functor.LaxMonoidal.μ U X Y ≫ U.map (β_ X Y).hom =
      (β_ (U.obj X) (U.obj Y)).hom ≫ Functor.LaxMonoidal.μ U Y X := by
  rw [← cancel_mono (Functor.Monoidal.μIso U Y X).inv]
  ext <;> simp [← U.map_comp]

theorem ambientValue {X : MarkedSSet.{u}} {C : SmallQuasicategory.{u}}
    (h : markedValue C = X) :
    U.obj X.obj = ambientMarkedEvaluation.diagram.presheaf.value (op C) := by
  subst X
  rfl

private theorem eval_raw (C D : SmallQuasicategory.{u}) {K : SSet.{u}}
    (f : K ⟶ (MarkedSSet.sharpMap (markedValue C) (markedValue D) : SSet.{u}))
    (g : U.obj K ⟶ (C ⟶[SSet.{u+1}] D))
    (hg' : g ≫ (homIso C D).hom = U.map f) :
    g ▷ U.obj C.1 ≫ ((β_ _ _).hom ≫ uncurry (catInfinity.homInclusion C D)) =
      Functor.LaxMonoidal.μ U _ _ ≫
        U.map ((β_ _ _).hom ≫ uncurry (f ≫ smallHomInclusion C D)) := by
  rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left,
    ← homIso_hom_inclusion, ← Category.assoc, hg']
  unfold liftedSmallHomInclusion
  rw [← Category.assoc, ← U.map_comp, uncurry_map_simplicialULiftExpComparison,
    U.map_comp, ← Category.assoc (Functor.LaxMonoidal.μ _ _ _), braiding, Category.assoc]

private theorem eval_action (C D : SmallQuasicategory.{u}) :
    ambientMarkedEvaluation.diagram.presheaf.action (op D) (op C) =
      (β_ _ _).hom ≫ uncurry (catInfinity.homInclusion C D) := by
  change (SimplicialPresheaf.ofAction (fun x ↦ (ambientMarkedValue x).obj)
    eval eval_id eval_comp).action _ _ = _
  rw [SimplicialPresheaf.ofAction_action]
  exact eval_eq (op D) (op C)

theorem evaluate {X Y : MarkedSSet.{u}} {C D : SmallQuasicategory.{u}}
    (hX : markedValue C = X) (hY : markedValue D = Y) {K : SSet.{u}}
    (f : K ⟶ (X ⟶[SSet.{u}] Y)) (g : U.obj K ⟶ (C ⟶[SSet.{u+1}] D))
    (hg : HEq (g ≫ (homIso C D).hom) (U.map f)) :
    (g ⊗ₘ eqToHom (ambientValue hX)) ≫
        ambientMarkedEvaluation.diagram.presheaf.action (op D) (op C) =
      Functor.LaxMonoidal.μ U _ _ ≫
        U.map ((β_ _ _).hom ≫ uncurry (f ≫ MarkedSSet.sharpMapIncl X Y)) ≫
        eqToHom (ambientValue hY) := by
  subst X Y
  have hg' := eq_of_heq hg
  rw [eqToHom_refl, eqToHom_refl, tensorHom_id, Category.comp_id, eval_action]
  exact eval_raw C D f g hg'

/-- A label on the lifted category gives exactly the values and all the
action simplices of the original diagram. -/
structure Evaluates (P : MarkedSimplicialPresheafDiagram B)
    (j : coherentYonedaLift B ⟶ ambientOppositeQuasicategories.{u}) : Prop where
  obj (x : B) : markedValue (j.obj (coherentYonedaLiftObject x)).unop = P.value x
  map (x y : B) : HEq
    (j.map (coherentYonedaLiftObject x) (coherentYonedaLiftObject y) ≫
      (homIso (j.obj (coherentYonedaLiftObject y)).unop (j.obj (coherentYonedaLiftObject x)).unop).hom)
    (U.map ((toEnrichedFunctor P).map (op y) (op x)))

variable {P : MarkedSimplicialPresheafDiagram B}
  {j : coherentYonedaLift B ⟶ ambientOppositeQuasicategories.{u}}

theorem Evaluates.component (h : Evaluates P j) (x y : B) :
    (j.map (coherentYonedaLiftObject x) (coherentYonedaLiftObject y) ⊗ₘ
      eqToHom (ambientValue (h.obj y))) ≫
        ambientMarkedEvaluation.diagram.presheaf.action (j.obj (coherentYonedaLiftObject x))
          (j.obj (coherentYonedaLiftObject y)) =
      Functor.LaxMonoidal.μ U _ _ ≫ U.map (P.diagram.presheaf.action x y) ≫
        eqToHom (ambientValue (h.obj x)) := by
  have he := evaluate (h.obj y) (h.obj x) ((toEnrichedFunctor P).map (op y) (op x))
    (j.map (coherentYonedaLiftObject x) (coherentYonedaLiftObject y)) (h.map x y)
  rw [toEnrichedFunctor_map_incl] at he
  exact he

section Iso

open SimplicialPresheafDiagram

variable {D : SmallSimplicialCategory.{u}}

private def diagramIso {F G : SimplicialPresheafDiagram D}
    (e : ∀ x, F.presheaf.value x ≅ G.presheaf.value x)
    (n : ∀ x y, F.presheaf.action x y ≫ (e x).hom =
      (x ⟶[SSet.{u}] y) ◁ (e y).hom ≫ G.presheaf.action x y) : F ≅ G where
  hom := SimplicialPresheaf.Transformation.ofAction (fun x ↦ (e x).hom) n
  inv := SimplicialPresheaf.Transformation.ofAction (fun x ↦ (e x).inv) (fun x y ↦ by
    rw [Iso.comp_inv_eq, Category.assoc, n, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
      whiskerLeft_id, Category.id_comp])
  hom_inv_id := by
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    rw [component_comp, component_id]
    simp only [SimplicialPresheafDiagram.component,
      SimplicialPresheaf.Transformation.mapValue_ofAction, Iso.hom_inv_id]
  inv_hom_id := by
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    rw [component_comp, component_id]
    simp only [SimplicialPresheafDiagram.component,
      SimplicialPresheaf.Transformation.mapValue_ofAction, Iso.inv_hom_id]

def Evaluates.iso (h : Evaluates P j) :
    diagram P.diagram ≅
      (SimplicialPresheafDiagram.restrict j).obj ambientMarkedEvaluation.diagram := by
  let e (x : B) := restrictValueIso j ambientMarkedEvaluation.diagram (coherentYonedaLiftObject x)
  let k (x : B) := eqToIso (value P.diagram x) ≪≫ eqToIso (ambientValue (h.obj x)) ≪≫ (e x).symm
  refine diagramIso (fun x ↦ k x.down) ?_
  rintro ⟨x⟩ ⟨y⟩
  apply (cancel_mono (e x).hom).1
  have n := restrictValueIso_action j ambientMarkedEvaluation.diagram
    (coherentYonedaLiftObject x) (coherentYonedaLiftObject y)
  dsimp only [k, e, Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, n, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← Category.assoc, action, Category.assoc, Category.assoc]
  erw [← h.component x y,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.id_comp]

end Iso

end RSTT.Grothendieck.Straightening.Lifted
