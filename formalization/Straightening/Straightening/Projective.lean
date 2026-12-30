import Straightening.Strictification
import Straightening.Enriched
import HigherToposTheory.Chapter3.EnrichedModel.OrdinaryEnrichedDiagrams
import LeanFormalizations.Quasicategories.EnrichedJoinExtension

/-!
# Comparing the two projective enrichments

The ends presenting the two mapping spaces have identical components.
We show that the ordinary conversion is bijective on the objects, that
it detects both model conditions, and that it preserves the enriched
identities and composition.
-/

open CategoryTheory MonoidalCategory HomotopicalAlgebra Limits Opposite
  SSet HigherToposTheory
open HigherToposTheory.StrictSimplicialDiagrams HigherToposTheory.NativeCoherentOpposite
open HigherToposTheory.MarkedSimplicialPresheafDiagram
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck.Straightening.Strictification

set_option backward.isDefEq.respectTransparency false
attribute [local instance] absoluteModel MarkedSSet.sharpOrdinaryEnrichment
attribute [local instance] sharpDiagramOrdinaryEnrichment

abbrev Raw (B : SmallSimplicialCategory.{u}) :=
  EnrichedFunctorCategory SSet.{u} (O B) MarkedSSet.{u}

variable {B : SmallSimplicialCategory.{u}}

private theorem extMarked {F G : MarkedSimplicialPresheafDiagram B}
    (h : F.diagram = G.diagram) (k : HEq F.marked G.marked) : F = G := by
  rcases F with ⟨d, m, _, _⟩
  rcases G with ⟨d', m', _, _⟩
  change d = d' at h
  subst d'
  change HEq m m' at k
  cases eq_of_heq k
  rfl

open scoped SimplicialSelfEnrichment in
theorem of_to (F : MarkedSimplicialPresheafDiagram B) :
    ofEnrichedFunctor (toEnrichedFunctor F) = F := by
  refine extMarked ?_ HEq.rfl
  apply SimplicialPresheafDiagram.ext
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) ?_
  intro x y
  rw [eqToHom_refl, Category.comp_id]
  exact toEnrichedFunctor_map_incl F x y

theorem to_of (G : EnrichedFunctor SSet.{u} Bᵒᵖ MarkedSSet.{u}) :
    toEnrichedFunctor (ofEnrichedFunctor G) = G := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) ?_
  intro x y
  rw [eqToHom_refl, Category.comp_id]
  apply (cancel_mono (MarkedSSet.sharpMapIncl (G.obj x) (G.obj y))).1
  exact toEnrichedFunctor_map_incl _ x y

theorem objects_bijective : Function.Bijective (toEnrichedFunctorDiagram B).obj := by
  refine ⟨fun F G h ↦ ?_, fun G ↦ ?_⟩
  · have h' := congrArg (fun X : Raw B ↦ ofEnrichedFunctor X.toEnrichedFunctor) h
    change ofEnrichedFunctor (toEnrichedFunctor F) = ofEnrichedFunctor (toEnrichedFunctor G) at h'
    rwa [of_to, of_to] at h'
  · exact ⟨ofEnrichedFunctor G.toEnrichedFunctor,
      congrArg EnrichedFunctorCategory.of (to_of G.toEnrichedFunctor)⟩

@[instance_reducible] def strictModel (B : SmallSimplicialCategory.{u}) :
    ModelCategory (Raw B) := (projective B).model

attribute [local instance] strictModel
local instance (B : SmallSimplicialCategory.{u}) :
    ModelCategory (EnrichedFunctorCategory SSet.{u} Bᵒᵖ MarkedSSet.{u}) := strictModel B

theorem fibers (B : SmallSimplicialCategory.{u}) :
    projectiveFibrations B =
      (fibrations (Raw B)).inverseImage (toEnrichedFunctorDiagram B) := by
  rw [(projective B).fibrations_eq]
  ext F G f
  change (∀ x : B, (MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp
    (component f x)) ↔ ∀ x : Bᵒᵖ, fibrations MarkedSSet.{u}
      (EnrichedFunctorCategory.component ((toEnrichedFunctorDiagram B).map f) x)
  simp only [toEnrichedFunctorDiagram_map_component, ambient.fib,
    inf_comm MarkedSSet.cofibrations]
  exact ⟨fun h x ↦ h x.unop, fun h x ↦ h (op x)⟩

theorem weaks (B : SmallSimplicialCategory.{u}) :
    objectwiseCartesianEquivalences B =
      (weakEquivalences (Raw B)).inverseImage (toEnrichedFunctorDiagram B) := by
  rw [(projective B).weakEquivalences_eq]
  ext F G f
  change (∀ x : B, MarkedSSet.absoluteCartesianEquivalences (component f x)) ↔
    ∀ x : Bᵒᵖ, weakEquivalences MarkedSSet.{u}
      (EnrichedFunctorCategory.component ((toEnrichedFunctorDiagram B).map f) x)
  simp only [toEnrichedFunctorDiagram_map_component, ambient.weak]
  exact ⟨fun h x ↦ h x.unop, fun h x ↦ h (op x)⟩

open Enriched

attribute [local instance] diagramModel

variable (S : SSet.{u})

theorem cofs : cofibrations (Diagrams S) =
    (cofibrations (Raw (Label S))).inverseImage (toEnrichedFunctorDiagram (Label S)) := by
  rw [← trivialFibrations_llp, ← trivialFibrations_llp (Raw (Label S))]
  have ht : trivialFibrations (Diagrams S) =
      (trivialFibrations (Raw (Label S))).inverseImage (toEnrichedFunctorDiagram (Label S)) := by
    rw [trivialFibrations, (models S).diagFib, (models S).diagWeak, fibers, weaks]
    rfl
  rw [ht]
  ext F G f
  let h : (trivialFibrations (Raw (Label S))).RespectsIso := by
    rw [← cofibrations_rlp]
    infer_instance
  exact @UnitCopower.inverseImage_llp_iff _ _ _ _ (enrichedFunctorEquivalence (Label S))
    (trivialFibrations (Raw (Label S))) h _ _ f

theorem bifibrant_iff (F : Diagrams S) :
    (IsCofibrant F ∧ IsFibrant F) ↔
      bifibrantDiagrams (O (Label S)) (⊤ : ObjectProperty MarkedSSet.{u})
        ((toEnrichedFunctorDiagram (Label S)).obj F) := by
  let E := toEnrichedFunctorDiagram (Label S)
  change _ ↔ (∀ _ : O (Label S), True) ∧ IsCofibrant (E.obj F) ∧ IsFibrant (E.obj F)
  rw [and_iff_right (fun _ ↦ trivial), isCofibrant_iff_of_isInitial
    (E.map (initial.to F)) (IsInitial.isInitialObj E _ initialIsInitial),
    isFibrant_iff_of_isTerminal (E.map (terminal.from F)) (IsTerminal.isTerminalObj E _ terminalIsTerminal)]
  rw [isCofibrant_iff F, isFibrant_iff F, cofibration_iff, fibration_iff, cofibration_iff,
    fibration_iff, cofs, (models S).diagFib, fibers]
  rfl

/-- Reinterpret a bifibrant presheaf as a strict enriched functor.
On the end presenting the simplicial mapping space the map is the identity. -/
def toStrict :
    EnrichedFunctor SSet.{u} (BifibrantObject (Diagrams S)) (Strict (Label S)) where
  obj X := ⟨(toEnrichedFunctorDiagram _).obj X.obj, (bifibrant_iff S _).mp X.property⟩
  map X Y := 𝟙 (diagramSharpMap X.obj Y.obj)
  map_id X := by
    let F := X.obj
    let G := (toEnrichedFunctorDiagram _).obj F
    change eId SSet.{u} F ≫ 𝟙 _ = eId SSet.{u} G
    rw [Category.comp_id, ← eHomEquiv_id, ← eHomEquiv_id]
    apply diagramSharpMap_hom_ext
    intro x
    change diagramSharpMapUnitEquiv F F (𝟙 F) ≫ diagramSharpMapProj F F x =
      eHomEquiv SSet.{u} (𝟙 G) ≫ EnrichedFunctorCategory.diagramEnrichedHomProjection
        G.toEnrichedFunctor G.toEnrichedFunctor (op x)
    rw [diagramSharpMapUnitEquiv_proj, EnrichedFunctorCategory.diagram_eHomEquiv_π,
      EnrichedFunctorCategory.component_id]
    have h : component (𝟙 F) x = 𝟙 (F.value x) :=
      MarkedSSet.hom_ext (by rw [component_hom]; exact SimplicialPresheafDiagram.component_id F.diagram x)
    rw [h]
    rfl
  map_comp X Y Z := by
    let E := toEnrichedFunctorDiagram (Label S)
    change diagramSharpMapComp X.obj Y.obj Z.obj ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} (E.obj X.obj) (E.obj Y.obj) (E.obj Z.obj)
    rw [Category.comp_id, id_tensorHom_id, Category.id_comp]
    apply diagramSharpMap_hom_ext
    intro x
    exact (diagramSharpMapComp_proj X.obj Y.obj Z.obj x).trans
      (EnrichedFunctorCategory.diagram_eComp_π (E.obj X.obj) (E.obj Y.obj) (E.obj Z.obj) (op x)).symm

theorem strict_bijective : Function.Bijective (toStrict S).obj := by
  constructor
  · intro X Y h
    exact ObjectProperty.FullSubcategory.ext
      (objects_bijective.1 (congrArg (fun Z : Strict (Label S) ↦ Z.obj) h))
  · intro G
    obtain ⟨F, hF⟩ := objects_bijective (B := Label S) |>.2 G.obj
    have hf := (bifibrant_iff S F).mpr (hF.symm ▸ G.property)
    exact ⟨⟨F, hf⟩, ObjectProperty.FullSubcategory.ext hF⟩

/-- A strict bijection on objects and isomorphisms on enriched homs give a
bijection on every simplex of the coherent nerve. -/
def nerveIso {C D : Type (u+1)} [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
    (F : EnrichedFunctor SSet.{u} C D)
    (hObj : Function.Bijective F.obj) (hMap : ∀ X Y, IsIso (F.map X Y)) :
    enrichedNerve C ≅ enrichedNerve D := by
  let f : enrichedNerve C ⟶ enrichedNerve D :=
    { app _ := ↾fun σ ↦ σ.comp SSet.{u} F
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ EnrichedFunctor.comp_assoc _ _ _ }
  have : IsIso f := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun d ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · intro g h e
      exact (existsUnique_enrichedFactor F hObj.1 hMap (g.comp SSet.{u} F)
        (fun z ↦ ⟨g.obj z, rfl⟩)).unique rfl e.symm
    · intro g
      obtain ⟨a, ha, -⟩ := existsUnique_enrichedFactor F hObj.1 hMap g
        (fun z ↦ hObj.2 (g.obj z))
      exact ⟨a, ha⟩
  exact asIso f

attribute [local instance] uliftEnrichment

abbrev Projectives := ULift.{u+1} (BifibrantObject (Diagrams S))

def liftedConversion : EnrichedFunctor SSet.{u} (Projectives S) (Strict (Label S)) where
  obj X := (toStrict S).obj X.down
  map X Y := (toStrict S).map X.down Y.down
  map_id X := (toStrict S).map_id X.down
  map_comp X Y Z := (toStrict S).map_comp X.down Y.down Z.down

theorem lifted_bijective : Function.Bijective (liftedConversion S).obj := by
  exact (strict_bijective S).comp (Equiv.ulift (α := BifibrantObject (Diagrams S))).bijective

abbrev Presentation := simplicialNerveFunctor.obj
  (bifibrantSimplicialCategory.{u,u+1,u,u+1} (Diagrams S))

/-- The very same source used by the marked unstraightening nerve. -/
def projectiveIso :
    Presentation S ≅ enrichedNerve (Strict (Label S)) :=
  simplicialNerveEnrichmentULiftIso.{u,u+1} (ForgetEnrichment SSet.{u} (Projectives S)) ≪≫
    nerveIso (liftedConversion S) (lifted_bijective S)
      (fun X Y ↦ inferInstanceAs (IsIso (𝟙 (diagramSharpMap X.down.obj Y.down.obj))))

def classifier : Presentation S ⟶
    functorSimplicialSet (SSet.uliftFunctor.{u+1,u}.obj S.op) catInfinity.{u} :=
  (projectiveIso S).hom ≫ classify S

theorem classifier_equivalence : SimplicialMap.IsCategoricalEquivalence (classifier S) :=
  (SimplicialMap.IsCategoricalEquivalence.of_isIso (projectiveIso S).hom).comp
    (classify_equivalence S)

end RSTT.Grothendieck.Straightening.Strictification
