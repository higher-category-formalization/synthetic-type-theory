import Straightening.Projective
import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter5.RealizationSingularYoneda

/-! # Computing the classifying diagram on a projectively bifibrant input -/

open CategoryTheory MonoidalCategory MonoidalClosed HomotopicalAlgebra Limits Opposite
  SSet HigherToposTheory
open HigherToposTheory.StrictSimplicialDiagrams HigherToposTheory.NativeCoherentOpposite
open HigherToposTheory.MarkedSimplicialPresheafDiagram
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section
universe u
namespace RSTT.Grothendieck.Straightening.Strictification
open Enriched
set_option backward.isDefEq.respectTransparency false
attribute [local instance] absoluteModel MarkedSSet.sharpOrdinaryEnrichment
attribute [local instance] sharpDiagramOrdinaryEnrichment diagramModel
attribute [local instance] uliftEnrichment coherentYonedaLiftObjectEnrichment

/-- Evaluating a nerve vertex uses the entire constant simplex in each degree. -/
private theorem vertex_curry {K A C : SSet.{u}} (f : A ⟶ functorSimplicialSet K C)
    (z : A _⦋0⦌) :
    functorSimplicialSetVertexEquiv K C (f.app (op ⦋0⦌) z) =
      CartesianMonoidalCategory.lift (𝟙 K) (SSet.const z) ≫ uncurry f := by
  rw [functorSimplicialSetVertexEquiv_apply]
  change A ⟶ (ihom K).obj C at f
  change _ ≫ uncurry (SSet.yonedaEquiv.symm (f.app _ z)) = _
  rw [← SSet.yonedaEquiv_symm_comp z f, uncurry_natural_left, ← Category.assoc]
  congr 1

private def relabel {B : SmallSimplicialCategory.{u}} {d : SimplexCategoryᵒᵖ}
    (σ : (simplicialNerveFunctor.obj B).obj d) :
    (enrichedNerve (ULift.{u+1} B)).obj d where
  obj x := ULift.up (σ.obj x)
  map := σ.map
  map_id := σ.map_id
  map_comp := σ.map_comp

private theorem relabel_eq {B : SmallSimplicialCategory.{u}} {d : SimplexCategoryᵒᵖ}
    (σ : (simplicialNerveFunctor.obj B).obj d) :
    (coherentYonedaLiftNerveIso B).hom.app d (ULift.up σ) =
      (simplicialNerveEnrichmentULiftIso.{u,u+1}
        (ForgetEnrichment SSet.{u} (ULift.{u+1} B))).inv.app d (relabel σ) := by
  rfl

section Eval

variable {C : SmallSimplicialCategory.{u}} {A : Type (u+1)} [Category.{u} A]
  [EnrichedOrdinaryCategory SSet.{u} A]
  {P : ObjectProperty (EnrichedFunctorCategory SSet.{u} C A)} {Q : ObjectProperty A}
  (hPQ : ∀ (F : P.FullSubcategory) (X : C), Q (F.obj.toEnrichedFunctor.obj X))

private def fullValue (F : P.FullSubcategory) :
    EnrichedFunctor SSet.{u} C Q.FullSubcategory where
  obj x := ⟨F.obj.toEnrichedFunctor.obj x, hPQ F x⟩
  map := F.obj.toEnrichedFunctor.map
  map_id := F.obj.toEnrichedFunctor.map_id
  map_comp := F.obj.toEnrichedFunctor.map_comp

private theorem evaluate_identity {J : Type u} [EnrichedCategory SSet.{u} J]
    (D : P.FullSubcategory) (β : EnrichedFunctor SSet.{u} J C) :
    evaluate C P Q hPQ (EnrichedOver.constant SSet.{u} J (C := ForgetEnrichment SSet.{u} P.FullSubcategory)
      (ForgetEnrichment.of SSet.{u} D)) β = β.comp _ (fullValue hPQ D) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun x y => ?_)
  change (evaluate _ _ _ _ _ _).map x y ≫ 𝟙 _ = _
  rw [Category.comp_id]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro f
  rw [evaluate_map_app]
  have k : ((EnrichedOver.constant SSet.{u} J (C := ForgetEnrichment SSet.{u} P.FullSubcategory)
      (ForgetEnrichment.of SSet.{u} D)).map x y).app n f =
        (eId SSet.{u} D.obj).app n PUnit.unit := by
    change (eHomEquiv SSet.{u} (𝟙 (ForgetEnrichment.of SSet.{u} D))).app n PUnit.unit = _
    rw [eHomEquiv_id]
    rfl
  erw [k]
  have h := congr($(EnrichedFunctorCategory.diagram_eId_π D.obj (β.obj x)).app n PUnit.unit)
  change (HigherToposTheory.EnrichedFunctorCategory.diagramEnrichedHomProjection
    D.obj.toEnrichedFunctor D.obj.toEnrichedFunctor (β.obj x)).app n
    ((eId SSet.{u} D.obj).app n PUnit.unit) = _ at h
  let g := (D.obj.toEnrichedFunctor.map (β.obj x) (β.obj y)).app n ((β.map x y).app n f)
  change compAt ((HigherToposTheory.EnrichedFunctorCategory.diagramEnrichedHomProjection
    D.obj.toEnrichedFunctor D.obj.toEnrichedFunctor (β.obj x)).app n
    ((eId SSet.{u} D.obj).app n PUnit.unit)) g = g
  rw [h]
  exact congr($(e_id_comp SSet.{u} _ _).app n g)

private abbrev nerveVertex {A : Type (u+1)} [EnrichedCategory SSet.{u} A] (x : A) :
    (enrichedNerve A) _⦋0⦌ :=
  (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} A)).symm x

private theorem constant_simplex {M : Type (u+1)} [EnrichedCategory SSet.{u} M]
    (D : M) (d : SimplexCategoryᵒᵖ) :
    (enrichedNerve M).map (d.unop.const ⦋0⦌ 0).op (nerveVertex D) =
      EnrichedOver.constant SSet.{u} _ (ForgetEnrichment.of SSet.{u} D) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun x y => ?_)
  change ((_ ≫ (CartesianMonoidalCategory.toUnit _ ≫ _)) ≫ 𝟙 _) = _
  rw [Category.comp_id, ← Category.assoc, CartesianMonoidalCategory.comp_toUnit]
  rfl

private theorem restriction_vertex {S : SSet.{u}} (L : coherentRealization.obj S ⟶ C)
    (D : P.FullSubcategory) (d : SimplexCategoryᵒᵖ) (s : S.obj d) :
    (functorSimplicialSetVertexEquiv _ _
      ((StrictSimplicialDiagrams.restriction C P Q hPQ L).app (op ⦋0⦌)
        (nerveVertex D))).app d (ULift.up s) =
      ((coherentRealizationAdjunction.homEquiv _ _ L).app d s).comp SSet.{u} (fullValue hPQ D) := by
  rw [vertex_curry, uncurry_restriction]
  change evaluate C P Q hPQ ((enrichedNerve P.FullSubcategory).map
    (d.unop.const ⦋0⦌ 0).op (nerveVertex D)) ((coherentRealizationAdjunction.homEquiv _ _ L).app d s) = _
  rw [constant_simplex]
  exact evaluate_identity hPQ D ((coherentRealizationAdjunction.homEquiv _ _ L).app d s)

end Eval

variable (S : SSet.{u}) (D : BifibrantObject (Diagrams S))

private theorem valueProof (d : Strict (Label S)) (x : O (Label S)) :
    bifibrantObjects (⊤ : ObjectProperty MarkedSSet.{u}) (d.obj.toEnrichedFunctor.obj x) :=
  ⟨trivial, ProjectiveModel.bifibrant_evaluation (O (Label S)) MarkedSSet.sharpEnrichedTensors
    MarkedSSet.sharpEnrichedCotensors (projective _) d.obj d.property.2.1 d.property.2.2 x⟩

def values : EnrichedFunctor SSet.{u} (O (Label S)) Values.{u} :=
  fullValue (C := O (Label S)) (A := MarkedSSet.{u})
    (Q := bifibrantObjects (⊤ : ObjectProperty MarkedSSet.{u}))
    (P := letI := (projective (Label S)).model
          bifibrantDiagrams (O (Label S)) (⊤ : ObjectProperty MarkedSSet.{u}))
    (valueProof S) ((toStrict S).obj D)

def raise {B : SmallSimplicialCategory.{u}} {M : Type (u+1)}
    [EnrichedCategory SSet.{u} M] (F : EnrichedFunctor SSet.{u} B M) :
    EnrichedFunctor SSet.{u} (ULift.{u+1} B) M where
  obj x := F.obj x.down
  map x y := F.map x.down y.down
  map_id x := F.map_id x.down
  map_comp x y z := F.map_comp x.down y.down z.down

private def low : EnrichedFunctor SSet.{u} (ULift.{u+1} (Label S.op))
    (ULift.{u} (BifibrantObject MarkedSSet.{u})) :=
  raise (B := Label S.op) (M := ULift.{u} (BifibrantObject MarkedSSet.{u}))
    (((coherentRealizationOpIso.app S).hom.comp _ (values S D)).comp _
      (toLift (A := MarkedSSet.{u})))

/-- Apply the original enriched diagram after reversing the realization of S.
The universe change lifts each Hom simplex. -/
def high : coherentYonedaLift (Label S.op) ⟶ ValuesLarge.{u} :=
  simplicialEnrichmentULiftMap.{u,u+1} (ULift.{u+1} (Label S.op))
    (D := ULift.{u} (BifibrantObject MarkedSSet.{u})) (low S D)

theorem high_map (x y : coherentYonedaLift (Label S.op)) :
    (high S D).map x y = SSet.uliftFunctor.{u+1,u}.map
      ((coherentRealizationOpIso.app S).hom.map x.down y.down ≫
        (toEnrichedFunctor D.obj).map ((coherentRealizationOpIso.app S).hom.obj x.down)
          ((coherentRealizationOpIso.app S).hom.obj y.down)) := by
  apply congrArg (SSet.uliftFunctor.{u+1,u}.map)
  exact Category.comp_id _

/-- The actual vertex associated to a bifibrant diagram. -/
def input : (Presentation S) _⦋0⦌ :=
  (coherentNerveVertexEquiv
    (bifibrantSimplicialCategory.{u,u+1,u,u+1} (Diagrams S))).symm (ULift.up D)

theorem projective_vertex :
    (projectiveIso S).hom.app (op ⦋0⦌) (input S D) = nerveVertex ((toStrict S).obj D) := by
  have h : (simplicialNerveEnrichmentULiftIso.{u,u+1}
      (ForgetEnrichment SSet.{u} (Projectives S))).hom.app (op ⦋0⦌) (input S D) =
      nerveVertex (ULift.up.{u+1} D) :=
    simplicialNerveEnrichmentULiftIso_ofObjects.{u,u+1}
      (ForgetEnrichment SSet.{u} (Projectives S)) _
  apply (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} (Strict (Label S)))).injective
  change (liftedConversion S).obj
    ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} (Projectives S)))
      ((simplicialNerveEnrichmentULiftIso.{u,u+1}
        (ForgetEnrichment SSet.{u} (Projectives S))).hom.app (op ⦋0⦌) (input S D))) = _
  rw [h]
  rfl

private theorem vertex_post {K A C : SSet.{u}} (f : A ⟶ C)
    (z : (functorSimplicialSet K A) _⦋0⦌) :
    functorSimplicialSetVertexEquiv K C (((ihom K).map f).app (op ⦋0⦌) z) =
      functorSimplicialSetVertexEquiv K A z ≫ f := by
  rw [functorSimplicialSetVertexEquiv_apply, functorSimplicialSetVertexEquiv_apply]
  change ((ihom K).obj A) _⦋0⦌ at z
  change _ ≫ uncurry (SSet.yonedaEquiv.symm (((ihom K).map f).app _ z)) =
    (_ ≫ uncurry (SSet.yonedaEquiv.symm z)) ≫ f
  rw [← SSet.yonedaEquiv_symm_comp z ((ihom K).map f), uncurry_natural_right, Category.assoc]

theorem high_obj (x : coherentYonedaLift (Label S.op)) :
    ((high S D).obj x).down.obj = (toEnrichedFunctor D.obj).obj
      ((coherentRealizationOpIso.app S).hom.obj x.down) := rfl

private def entry := functorSimplicialSetVertexEquiv _ _
  ((restriction S).app (op ⦋0⦌) (nerveVertex ((toStrict S).obj D)))

private theorem entry_app (d : SimplexCategoryᵒᵖ) (s : S.op.obj d) :
    (entry S D).app d (ULift.up s) =
      ((coherentRealizationAdjunction.homEquiv _ _ (coherentRealizationOpIso.app S).hom).app
        d s).comp SSet.{u} (values S D) := by
  exact restriction_vertex (C := O (Label S)) (A := MarkedSSet.{u})
    (Q := bifibrantObjects (⊤ : ObjectProperty MarkedSSet.{u}))
    (P := letI := (projective (Label S)).model
          bifibrantDiagrams (O (Label S)) (⊤ : ObjectProperty MarkedSSet.{u}))
    (valueProof S) (coherentRealizationOpIso.app S).hom ((toStrict S).obj D) d s

private theorem compose {B C : SmallSimplicialCategory.{u}} {d : SimplexCategoryᵒᵖ}
    {M N : Type (u+1)} [EnrichedCategory SSet.{u} M] [EnrichedCategory SSet.{u} N]
    (σ : (simplicialNerveFunctor.obj B).obj d) (u : B ⟶ C)
    (F : EnrichedFunctor SSet.{u} C M) (G : EnrichedFunctor SSet.{u} M N) :
    ((σ.comp SSet.{u} u).comp SSet.{u} F).comp SSet.{u} G =
      (relabel σ).comp SSet.{u} (raise (B := B) ((u.comp SSet.{u} F).comp SSet.{u} G)) := by
  rw [EnrichedFunctor.comp_assoc σ u F, EnrichedFunctor.comp_assoc σ]
  rfl

private theorem entry_comparison :
    entry S D ≫ (commonIso (A := MarkedSSet.{u})).hom =
      SSet.uliftFunctor.{u+1,u}.map (coherentRealizationAdjunction.unit.app S.op) ≫
      (coherentYonedaLiftNerveIso (Label S.op)).hom ≫ simplicialNerveFunctor.map (high S D) := by

  let i := simplicialNerveEnrichmentULiftIso.{u,u+1}
    (ForgetEnrichment SSet.{u} (ULift.{u} (BifibrantObject MarkedSSet.{u})))
  let j := simplicialNerveEnrichmentULiftIso.{u,u+1}
    (ForgetEnrichment SSet.{u} (ULift.{u+1} (Label S.op)))
  have h : simplicialNerveFunctor.map (high S D) ≫ i.hom =
      j.hom ≫ simplicialNerveMapOfEnrichedFunctor.{u,u+1} (ULift.{u+1} (Label S.op)) (low S D) :=
    simplicialNerveEnrichmentULiftIso_naturality.{u,u+1}
      (ULift.{u+1} (Label S.op)) (low S D)
  apply (cancel_mono i.hom).mp
  change (entry S D ≫ (liftIso (A := MarkedSSet.{u})).hom ≫ i.inv) ≫ i.hom = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    Category.assoc, h]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨s⟩
  let σ := (coherentRealizationAdjunction.unit.app S.op).app d s
  have w : j.hom.app d ((coherentYonedaLiftNerveIso (Label S.op)).hom.app d (ULift.up σ)) =
      relabel σ := by
    rw [relabel_eq]
    exact CategoryTheory.Iso.inv_hom_id_apply (j.app d) _
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, entry_app]
  change _ = (simplicialNerveMapOfEnrichedFunctor.{u,u+1} (ULift.{u+1} (Label S.op)) (low S D)).app d
    (j.hom.app d ((coherentYonedaLiftNerveIso (Label S.op)).hom.app d (ULift.up σ)))
  rw [w]
  rw [Adjunction.homEquiv_apply]
  exact compose (B := Label S.op) (C := O (Label S)) (d := d) (M := Values.{u})
    (N := ULift.{u} (BifibrantObject MarkedSSet.{u})) σ (coherentRealizationOpIso.app S).hom
    (values S D) (toLift (A := MarkedSSet.{u}))

/-- The classifier sends the given vertex to the nerve of its evaluated diagram
precomposed with the unit on the opposite base. -/
theorem classifier_vertex :
    functorSimplicialSetVertexEquiv _ _ ((classifier S).app (op ⦋0⦌) (input S D)) =
      SSet.uliftFunctor.{u+1,u}.map (coherentRealizationAdjunction.unit.app S.op) ≫
      (coherentYonedaLiftNerveIso (Label S.op)).hom ≫
      simplicialNerveFunctor.map (high S D) ≫ catToCommon.inv := by
  unfold classifier classify
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, projective_vertex,
    NatTrans.comp_app, ConcreteCategory.comp_apply]
  refine (vertex_post (K := SSet.uliftFunctor.{u+1,u}.obj S.op) valueIso.hom
    ((restriction S).app (op ⦋0⦌) (nerveVertex ((toStrict S).obj D)))).trans ?_
  change entry S D ≫ (commonIso (A := MarkedSSet.{u})).hom ≫ catToCommon.inv = _
  rw [← Category.assoc, entry_comparison, Category.assoc, Category.assoc]

end RSTT.Grothendieck.Straightening.Strictification
