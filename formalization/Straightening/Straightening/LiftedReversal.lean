module

public import HigherToposTheory.Chapter1.CoherentRealizationOpposite
public import HigherToposTheory.Chapter3.PointedSpacesClassifier
public import HigherToposTheory.Chapter5.RealizationSingularYoneda
public import Straightening.Lifted
public import HigherToposTheory.Chapter4.CorepresentableLeftFibrations
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter4.CorepresentableLeftFibrations
import all HigherToposTheory.Chapter5.RealizationSingularYoneda

/-!
# Opposites of the raised coherent nerve

Path reversal on each ordinal commutes with change of universe.
We use this to compare labels over the opposite base.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.NativeCoherentOpposite LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Straightening.Lifted

set_option backward.isDefEq.respectTransparency false
attribute [local instance] coherentYonedaLiftObjectEnrichment
local notation "I" => coherentYonedaLiftNerveIso

abbrev reversal (B : SmallSimplicialCategory.{u}) : (simplicialNerveFunctor.obj B).op ≅ simplicialNerveFunctor.obj (O B) :=
  simplicialNerveOppositeIso (ForgetEnrichment SSet.{u} B)

@[expose] def transpose {A B : SmallSimplicialCategory.{u}} (f : O A ⟶ B) : A ⟶ O B :=
  toOpOpHom A ≫ enrichedOp.map f

theorem reverse_nerve {A B : SmallSimplicialCategory.{u}} (f : O A ⟶ B) :
    opFunctor.map ((reversal A).hom ≫ simplicialNerveFunctor.map f) ≫ (reversal B).hom =
    (opFunctorCompOpFunctorIso.app (simplicialNerveFunctor.obj A)).hom ≫ simplicialNerveFunctor.map (transpose f) := by
  rw [← cancel_epi (opFunctor.map (reversal A).inv), Functor.map_comp, ← Category.assoc,
    ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, opFunctor.map_id, Category.id_comp]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) ?_
  intro x y
  change ((_ ≫ _) ≫ 𝟙 _) = ((_ ≫ _) ≫ 𝟙 _ ≫ _)
  simp only [Category.id_comp, Category.comp_id, Category.assoc, revBack, enrichedOp, opHom, opOpHom]
  rfl

def oppositeLift (B : SmallSimplicialCategory.{u}) :
    O (coherentYonedaLift B) ⟶ coherentYonedaLift (O B) where
  obj x := ULift.up (op x.unop.down)
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    rw [Category.comp_id, id_tensorHom_id, Category.id_comp]
    exact liftComposition_op (show B from z.unop.down) y.unop.down x.unop.down

theorem nerve_op (B : SmallSimplicialCategory.{u}) :
    opFunctor.map (I B).hom ≫ (reversal (coherentYonedaLift B)).hom ≫ simplicialNerveFunctor.map (oppositeLift B) =
    U.map (reversal B).hom ≫ (I (O B)).hom := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  let y := opObjEquiv x
  let z := (I B).hom.app d y
  let r := revForward.{u + 1} d.unop
  let r' := revForward.{u} d.unop
  let l := uliftOrdinalEnrichedFunctor.{u, u + 1} d.unop.len
  let T := cosimplicialThickening.{u}.obj d.unop
  let V := SSet.{u + 1}
  change (r.comp V (enrichedOppositeFunctor z)).comp V (oppositeLift B) =
    (I (O B)).hom.app d ((U.map (reversal B).hom).app d y)
  apply (ordinalPrecomp (O B) d.unop).injective
  erw [nerveSimplexEquiv_precomp]
  have hz : l.comp V z = enrichedFunctorTransport U (relabel y.down) := by
    have h := nerveSimplexEquiv_precomp B d y
    simp only [ordinalPrecomp, EnrichedFunctor.precompEquiv_apply] at h
    exact h
  have ho : enrichedOppositeFunctor (l.comp V z) = (enrichedOppositeFunctor l).comp V
        (enrichedOppositeFunctor z) := rfl
  have h : l.comp V r = (enrichedFunctorTransport U r').comp V
      ((lowerOpposite T).comp V (enrichedOppositeFunctor l)) :=
    liftOrdinalEnrichedFunctor_reverse d.unop
  simp only [ordinalPrecomp, EnrichedFunctor.precompEquiv_apply]
  change l.comp V ((r.comp V (enrichedOppositeFunctor z)).comp V (oppositeLift B)) =
    enrichedFunctorTransport U (relabel (A := T) (B := O B) (r'.comp SSet.{u} (enrichedOppositeFunctor y.down)))
  rw [← EnrichedFunctor.comp_assoc, ← EnrichedFunctor.comp_assoc, h]
  simp only [EnrichedFunctor.comp_assoc]
  rw [← EnrichedFunctor.comp_assoc (enrichedOppositeFunctor l), ← ho, hz]
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) ?_
  intro b c
  simp only [EnrichedFunctor.comp_map, lowerOpposite, enrichedOppositeFunctor, oppositeLift,
    relabel, Category.comp_id, Category.id_comp, eqToHom_refl]
  exact (U.map_comp _ _).symm

def reverseLabel (S : SSet.{u}) : coherentYonedaLift (coherentRealization.obj S.op) ⟶
    coherentYonedaLift (O (coherentRealization.obj S)) :=
  liftMap (coherentRealizationOpIso.app S).hom

abbrev unitLift (S : SSet.{u}) :
    U.obj S ⟶ simplicialNerveFunctor.obj (coherentYonedaLift (coherentRealization.obj S)) :=
  U.map (coherentRealizationAdjunction.unit.app S) ≫
    (coherentYonedaLiftNerveIso (coherentRealization.obj S)).hom

theorem unit_reverse (S : SSet.{u}) :
    unitLift S.op ≫ simplicialNerveFunctor.map (reverseLabel S) =
    opFunctor.map (unitLift S) ≫ (reversal (coherentYonedaLift (coherentRealization.obj S))).hom ≫
      simplicialNerveFunctor.map (oppositeLift (coherentRealization.obj S)) := by
  have h := coherentRealization_adjunct_op (𝟙 (coherentRealization.obj S))
  erw [enrichedOp.map_id, Category.comp_id, Adjunction.homEquiv_apply, Adjunction.homEquiv_apply,
    simplicialNerveFunctor.map_id, Category.comp_id] at h
  unfold unitLift reverseLabel
  rw [opFunctor.map_comp, Category.assoc, Category.assoc, nerve_op]
  erw [← coherentYonedaLiftNerveIso_naturality, ← U.map_comp_assoc, h, U.map_comp, Category.assoc]

theorem reverse_unit {C : SmallSimplicialCategory.{u+1}} (S : SSet.{u})
    (k : coherentYonedaLift (O (coherentRealization.obj S)) ⟶ C) :
    opFunctor.map (unitLift S.op ≫ simplicialNerveFunctor.map (reverseLabel S) ≫
      simplicialNerveFunctor.map k) ≫ (reversal C).hom =
    (opFunctorCompOpFunctorIso.app (U.obj S)).hom ≫ unitLift S ≫
      simplicialNerveFunctor.map (transpose (oppositeLift (coherentRealization.obj S) ≫ k)) := by
  rw [← Category.assoc, unit_reverse, Category.assoc, Category.assoc,
    ← simplicialNerveFunctor.map_comp, opFunctor.map_comp, Category.assoc, reverse_nerve,
    ← Category.assoc]
  exact congrArg (fun f ↦ f ≫ simplicialNerveFunctor.map (transpose
    (oppositeLift (coherentRealization.obj S) ≫ k)))
    (opFunctorCompOpFunctorIso.hom.naturality (unitLift S))

end RSTT.Grothendieck.Straightening.Lifted
