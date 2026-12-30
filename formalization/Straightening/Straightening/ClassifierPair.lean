import Straightening.PresentationMap
import HigherToposTheory.Chapter3.EnrichedModel.RestrictionQuillenEquivalence

/-! # Evaluating a classifier on the product of index and parameters

The simplicial parameter is the whole projective nerve. The construction
keeps the original enriched Hom simplices until taking the large nerve.
-/

open CategoryTheory MonoidalCategory MonoidalClosed HomotopicalAlgebra Limits Opposite
  SSet HigherToposTheory
open HigherToposTheory.StrictSimplicialDiagrams HigherToposTheory.NativeCoherentOpposite
open HigherToposTheory.RestrictionEquivalence
open HigherToposTheory.MarkedSimplicialPresheafDiagram (sharpDiagramOrdinaryEnrichment)
open scoped Simplicial

noncomputable section
universe u v w

namespace RSTT.Grothendieck.Straightening.Strictification.Parametric
open Enriched
set_option backward.isDefEq.respectTransparency false
attribute [local instance] absoluteModel MarkedSSet.sharpOrdinaryEnrichment
attribute [local instance] sharpDiagramOrdinaryEnrichment diagramModel
attribute [local instance] uliftEnrichment prodEnrichment

section Pair

variable (A : Type (u+1)) [EnrichedCategory SSet.{u} A] (B : SmallSimplicialCategory.{u})

def second : EnrichedFunctor SSet.{u} (A × B) B where
  obj p := p.2
  map _ _ := prod.snd
  map_id _ := prod.lift_snd _ _
  map_comp x y z := prodComp_snd (V := SSet.{u}) x y z

theorem second_pair {J : Type v} [EnrichedCategory SSet.{u} J]
    (α : EnrichedFunctor SSet.{u} J A) (β : EnrichedFunctor SSet.{u} J B) :
    (prodPair α β).comp _ (second A B) = β :=
  EnrichedFunctor.ext _ (fun _ => rfl) (fun a b => by
    change (prod.lift (α.map a b) (β.map a b) ≫ prod.snd) ≫ 𝟙 _ = _
    exact (Category.comp_id _).trans (prod.lift_snd _ _))

theorem pair_pre {J : Type v} [EnrichedCategory SSet.{u} J]
    {J' : Type w} [EnrichedCategory SSet.{u} J']
    (α : EnrichedFunctor SSet.{u} J A) (β : EnrichedFunctor SSet.{u} J B)
    (k : EnrichedFunctor SSet.{u} J' J) :
    prodPair (k.comp _ α) (k.comp _ β) = k.comp _ (prodPair α β) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun x y => ?_)
  change prod.lift (k.map x y ≫ α.map _ _) (k.map x y ≫ β.map _ _) ≫ 𝟙 _ =
    k.map x y ≫ prod.lift _ _
  rw [Category.comp_id, prod.comp_lift]

def pairNerve :
    lift.obj (simplicialNerveFunctor.obj B) ⊗ enrichedNerve A ⟶ enrichedNerve (A × B) where
  app _ := ↾fun (x,y) => prodPair y x.down
  naturality _ _ θ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x,y⟩
    exact pair_pre A B y x.down (SimplicialThickening.functor θ.unop.toOrderHom.uliftMap)

end Pair

section Evaluation

variable {C : SmallSimplicialCategory.{u}} {A : Type (u+1)} [Category.{u} A]
  [EnrichedOrdinaryCategory SSet.{u} A]
  {P : ObjectProperty (EnrichedFunctorCategory SSet.{u} C A)} {Q : ObjectProperty A}
  (hPQ : ∀ (F : P.FullSubcategory) (X : C), Q (F.obj.toEnrichedFunctor.obj X))

theorem eval_pre {J : Type v} [EnrichedCategory SSet.{u} J]
    {J' : Type w} [EnrichedCategory SSet.{u} J']
    (α : EnrichedFunctor SSet.{u} J P.FullSubcategory)
    (β : EnrichedFunctor SSet.{u} J C) (k : EnrichedFunctor SSet.{u} J' J) :
    evaluate C P Q hPQ (k.comp _ α) (k.comp _ β) = k.comp _ (evaluate C P Q hPQ α β) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun x y => ?_)
  change (evaluate _ _ _ _ _ _).map x y ≫ 𝟙 _ = _
  simp only [evaluate, EnrichedFunctor.comp, Category.comp_id, ← Category.assoc,
    CartesianMonoidalCategory.comp_lift]

end Evaluation

variable {S T U : SSet.{u}}

abbrev Domain (S T : SSet.{u}) := Projectives S × O (Label T)

def shape (S : SSet.{u}) : S.op ⟶ simplicialNerveFunctor.obj (O (Label S)) :=
  coherentRealizationAdjunction.homEquiv _ _ (coherentRealizationOpIso.app S).hom

def idx (t : T ⟶ U) : O (Label T) ⟶ O (Label U) := opHom (coherentRealization.map t)

theorem shape_natural (t : T ⟶ U) :
    opFunctor.map t ≫ shape U = shape T ≫ simplicialNerveFunctor.map (idx t) := by
  unfold shape
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right]
  exact congrArg (coherentRealizationAdjunction.homEquiv _ _) (coherentRealizationOpIso.hom.naturality t)

def low (S : SSet.{u}) : Presentation S ≅ enrichedNerve (Projectives S) :=
  simplicialNerveEnrichmentULiftIso.{u,u+1} (ForgetEnrichment SSet.{u} (Projectives S))

def inputs (S T : SSet.{u}) : lift.obj T.op ⊗ Presentation S ⟶ enrichedNerve (Domain S T) :=
  (lift.map (shape T) ⊗ₘ (low S).hom) ≫ pairNerve (Projectives S) (O (Label T))

abbrev supported (U : SSet.{u}) :=
  letI := (projective (Label U)).model
  bifibrantDiagrams (O (Label U)) (⊤ : ObjectProperty MarkedSSet.{u})

abbrev valid := bifibrantObjects (⊤ : ObjectProperty MarkedSSet.{u})

theorem valid_value (U : SSet.{u}) (d : Strict (Label U)) (x : O (Label U)) :
    valid (d.obj.toEnrichedFunctor.obj x) :=
  ⟨trivial, ProjectiveModel.bifibrant_evaluation (O (Label U)) MarkedSSet.sharpEnrichedTensors
    MarkedSSet.sharpEnrichedCotensors (projective _) d.obj d.property.2.1 d.property.2.2 x⟩

abbrev induce {A D : Type (u+1)} [EnrichedCategory SSet.{u} A] [EnrichedCategory SSet.{u} D]
    (F : EnrichedFunctor SSet.{u} A D) : enrichedNerve A ⟶ enrichedNerve D :=
  simplicialNerveMapOfEnrichedFunctor.{u,u+1} A F

theorem induce_comp {A D E : Type (u+1)} [EnrichedCategory SSet.{u} A]
    [EnrichedCategory SSet.{u} D] [EnrichedCategory SSet.{u} E]
    (F : EnrichedFunctor SSet.{u} A D) (G : EnrichedFunctor SSet.{u} D E) :
    induce (F.comp _ G) = induce F ≫ induce G := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  exact fun σ => (EnrichedFunctor.comp_assoc σ F G).symm

def atPair (D : EnrichedFunctor SSet.{u} (Projectives S) (Strict (Label U)))
    (i : O (Label T) ⟶ O (Label U)) : EnrichedFunctor SSet.{u} (Domain S T) Values.{u} :=
  evaluate (O (Label U)) (supported U) valid (valid_value U)
    ((prodFst _ (Projectives S) (O (Label T))).comp _ D)
    ((second (Projectives S) (O (Label T))).comp _ i)

theorem at_pair (D : EnrichedFunctor SSet.{u} (Projectives S) (Strict (Label U)))
    (i : O (Label T) ⟶ O (Label U))
    {J : Type v} [EnrichedCategory SSet.{u} J] (α : EnrichedFunctor SSet.{u} J (Projectives S))
    (β : EnrichedFunctor SSet.{u} J (O (Label T))) :
    (prodPair α β).comp _ (atPair (S := S) (T := T) (U := U) D i) =
      evaluate (O (Label U)) (supported U) valid (valid_value U) (α.comp _ D) (β.comp _ i) := by
  unfold atPair
  rw [← eval_pre, ← EnrichedFunctor.comp_assoc, ← EnrichedFunctor.comp_assoc,
    prodPair_comp_prodFst, second_pair]

theorem inputs_induce (D : EnrichedFunctor SSet.{u} (Projectives S) (Strict (Label U)))
    (i : O (Label T) ⟶ O (Label U)) :
    inputs S T ≫ induce (atPair (S := S) (T := T) (U := U) D i) =
    (lift.map (shape T ≫ simplicialNerveFunctor.map i) ⊗ₘ ((low S).hom ≫ induce D)) ≫
      nerveEvaluation (O (Label U)) (supported U) valid (valid_value U) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨x,y⟩
  exact at_pair (S := S) (T := T) (U := U) D i ((low S).hom.app _ y) ((shape T).app _ x.down)

abbrev Replacement (S T : SSet.{u}) :=
  EnrichedFunctor SSet.{u} (BifibrantObject (Diagrams S)) (BifibrantObject (Diagrams T))

def converted (Q : Replacement S T) :
    EnrichedFunctor SSet.{u} (Projectives S) (Strict (Label T)) :=
  (relabelBifibrant (A := Diagrams S) (B := Diagrams T) Q).comp _ (liftedConversion T)

theorem converted_natural (Q : Replacement S T) :
    (low S).hom ≫ induce (converted Q) = mapPresentation Q ≫ (projectiveIso T).hom := by
  unfold converted
  rw [induce_comp, ← Category.assoc]
  have h := simplicialNerveEnrichmentULiftIso_naturality.{u,u+1} (Projectives S)
    (D := Projectives T) (relabelBifibrant (A := Diagrams S) (B := Diagrams T) Q)
  change (_ ≫ _) ≫ _ = _ ≫ (low T).hom ≫ induce (liftedConversion T)
  rw [← Category.assoc]
  exact congrArg (· ≫ induce (liftedConversion T)) h.symm

def lhs (Q : Replacement S T) : EnrichedFunctor SSet.{u} (Domain S T) Values.{u} :=
  atPair (S := S) (T := T) (U := T) (converted Q) (𝟙 _)

def rhs (t : T ⟶ S) : EnrichedFunctor SSet.{u} (Domain S T) Values.{u} :=
  atPair (S := S) (T := T) (U := S) (liftedConversion S) (idx t)

theorem classifier_uncurry (S : SSet.{u}) :
    uncurry (classifier S) =
      (lift.map (shape S) ⊗ₘ (projectiveIso S).hom) ≫
        nerveEvaluation (O (Label S)) (supported S) valid (valid_value S) ≫ valueIso.hom := by
  rw [classifier, classify, uncurry_natural_left, uncurry_natural_right]
  change _ ◁ _ ≫ uncurry (StrictSimplicialDiagrams.restriction (O (Label S))
      (supported S) valid (valid_value S) (coherentRealizationOpIso.app S).hom) ≫ _ = _
  rw [uncurry_restriction, Category.assoc, ← Category.assoc, ← tensorHom_def']
  rfl

theorem lhs_eq (Q : Replacement S T) :
    uncurry (mapPresentation Q ≫ classifier T) =
      inputs S T ≫ induce (lhs Q) ≫ valueIso.hom := by
  rw [← Category.assoc, lhs, inputs_induce, converted_natural,
    simplicialNerveFunctor.map_id, Category.comp_id, Category.assoc, uncurry_natural_left,
    classifier_uncurry, ← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]

theorem rhs_eq (t : T ⟶ S) :
    uncurry (classifier S ≫ (pre (lift.map (opFunctor.map t))).app catInfinity) =
      inputs S T ≫ induce (rhs t) ≫ valueIso.hom := by
  rw [← Category.assoc, rhs, inputs_induce, ← shape_natural, Category.assoc, uncurry_pre_app,
    classifier_uncurry, ← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
    Category.id_comp, CategoryTheory.Functor.map_comp]
  rfl

end RSTT.Grothendieck.Straightening.Strictification.Parametric
