import Straightening.Vertex
import Straightening.LiftedReversal
import Straightening.LiftedEvaluation

/-!
# Factoring a raised projective diagram through the ambient comparison

The change of sharp enrichment is an identity on the objects and on
all the lifted action simplices. We extract an actual enriched label
of naturally marked quasicategories.
-/

open CategoryTheory HomotopicalAlgebra MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.StrictSimplicialDiagrams HigherToposTheory.NativeCoherentOpposite
open HigherToposTheory.MarkedSimplicialPresheafDiagram
open HigherToposTheory.CatInfinityMarkedModel
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Straightening.Strictification

set_option backward.isDefEq.respectTransparency false

attribute [local instance] absoluteModel MarkedSSet.sharpOrdinaryEnrichment
attribute [local instance] sharpDiagramOrdinaryEnrichment Enriched.diagramModel
attribute [local instance] uliftEnrichment coherentYonedaLiftObjectEnrichment

open Enriched Lifted

private abbrev model (E : EnrichedCategory SSet.{u} MarkedSSet.{u}) :=
  @bifibrantSimplicialCategory.{u,u+1,u,0} MarkedSSet.{u} _ ambient.model E

private theorem change_obj {E E' : EnrichedCategory SSet.{u} MarkedSSet.{u}} (h : E' = E)
    {X Y : SmallSimplicialCategory.{u+1}} (hx : X = model E) (hy : Y = model E')
    (i : Y ≅ X) (hi : i = eqToIso (hy.trans ((congrArg model h).trans hx.symm)))
    (p : Y → MarkedSSet.{u}) (q : X → MarkedSSet.{u})
    (hp : HEq p (fun t : model E' ↦ t.down.obj))
    (hq : HEq q (fun t : model E ↦ t.down.obj))
    {C : SmallSimplicialCategory.{u+1}} (F : C ⟶ X) (x : C) :
    p ((F ≫ i.inv).obj x) = q (F.obj x) := by
  subst i X Y E'
  cases eq_of_heq hp
  cases eq_of_heq hq
  rfl

private theorem change_map {E E' : EnrichedCategory SSet.{u} MarkedSSet.{u}} (h : E' = E)
    {X Y : SmallSimplicialCategory.{u+1}} (hx : X = model E) (hy : Y = model E')
    (i : Y ≅ X) (hi : i = eqToIso (hy.trans ((congrArg model h).trans hx.symm)))
    {C : SmallSimplicialCategory.{u+1}} (F : C ⟶ X) (x y : C) :
    HEq ((F ≫ i.inv).map x y) (F.map x y) := by
  subst i X Y E'
  exact heq_of_eq (Category.comp_id _)

private theorem change :
    MarkedSSet.sharpOrdinaryEnrichment.{u}.toEnrichedCategory =
      (inferInstance : EnrichedCategory SSet.{u} MarkedSSet.SharpEnrichment.{u}) :=
  sharp_eq.symm

abbrev compareValues := comparison ambient.{u}.cof ambient.fibrant

variable {C : SmallSimplicialCategory.{u+1}} (F : C ⟶ ValuesLarge.{u})

theorem factor_exists :
    ∃ k : C ⟶ catInfinitySimplicial.{u}, k ≫ compareValues = F ≫ changeModel.inv := by
  have hObj : Function.Bijective compareValues.{u}.obj := by
    constructor
    · intro X Y h
      exact (bifibrantObjectEquiv ambient.fibrant ambient.cof).injective (congrArg ULift.down h)
    · intro X
      exact ⟨(bifibrantObjectEquiv ambient.fibrant ambient.cof).symm X.down,
        congrArg ULift.up (Equiv.apply_symm_apply _ _)⟩
  have hMap : ∀ x y, IsIso (compareValues.{u}.map x y) := fun x y ↦ by
    change IsIso (homIso x y).hom
    infer_instance
  exact (existsUnique_enrichedFactor compareValues hObj.1 hMap (F ≫ changeModel.inv)
    (fun x ↦ hObj.2 _)).exists

def factor : C ⟶ catInfinitySimplicial.{u} := (factor_exists F).choose

theorem factor_nerve :
    simplicialNerveFunctor.map (factor F) = simplicialNerveFunctor.map F ≫ catToCommon.inv := by
  rw [← cancel_mono catToCommon.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change _ ≫ simplicialNerveFunctor.map compareValues ≫
    simplicialNerveFunctor.map changeModel.hom = _
  rw [← Category.assoc, ← simplicialNerveFunctor.map_comp, factor, (factor_exists F).choose_spec,
    ← simplicialNerveFunctor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem factor_obj (x : C) :
    markedValue ((factor F).obj x) = (F.obj x).down.obj := by
  change ((factor F ≫ compareValues).obj x).down.obj = _
  rw [factor, (factor_exists F).choose_spec]
  exact change_obj (X := ValuesLarge) (Y := CatInfinityMarkedModel.simplicialModel)
    change.symm rfl rfl changeModel rfl (fun t ↦ t.down.obj) (fun t ↦ t.down.obj)
    HEq.rfl HEq.rfl F x

theorem factor_map (x y : C) :
    HEq ((factor F).map x y ≫ (homIso ((factor F).obj x) ((factor F).obj y)).hom)
      (F.map x y) := by
  change HEq ((factor F ≫ compareValues).map x y) _
  rw [factor, (factor_exists F).choose_spec]
  exact change_map (X := ValuesLarge) (Y := CatInfinityMarkedModel.simplicialModel)
    change.symm rfl rfl changeModel rfl F x y

section Label

variable (S : SSet.{u}) (D : BifibrantObject (Diagrams S))

private def raw : EnrichedFunctor SSet.{u} (ULift.{u+1} (O (Label S)))
    (ULift.{u} (BifibrantObject MarkedSSet.{u})) :=
  raise (B := O (Label S)) (M := ULift.{u} (BifibrantObject MarkedSSet.{u}))
    ((values S D).comp _ (toLift (A := MarkedSSet.{u})))

def raised : coherentYonedaLift (O (Label S)) ⟶ ValuesLarge.{u} :=
  simplicialEnrichmentULiftMap.{u,u+1} (ULift.{u+1} (O (Label S)))
    (D := ULift.{u} (BifibrantObject MarkedSSet.{u})) (raw S D)

theorem high_eq : high S D = reverseLabel S ≫ raised S D := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) ?_
  intro x y
  rw [eqToHom_refl, Category.comp_id, high_map, U.map_comp]
  rfl

def index : coherentYonedaLift (Label S) ⟶ ambientOppositeQuasicategories.{u} :=
  Lifted.transpose (oppositeLift (Label S) ≫ factor (raised S D))

theorem index_evaluates : Evaluates D.obj (index S D) := by
  constructor
  · intro x
    exact factor_obj (raised S D) (coherentYonedaLiftObject (B := O (Label S)) (op x))
  · intro x y
    let G := factor (raised S D)
    let a := coherentYonedaLiftObject (B := O (Label S)) (op y)
    let b := coherentYonedaLiftObject (B := O (Label S)) (op x)
    change HEq ((𝟙 _ ≫ 𝟙 _ ≫ G.map a b) ≫ (homIso (G.obj a) (G.obj b)).hom) _
    rw [Category.id_comp, Category.id_comp]
    apply (factor_map (raised S D) a b).trans
    apply heq_of_eq
    apply congrArg U.map
    exact Category.comp_id _

end Label

end RSTT.Grothendieck.Straightening.Strictification
