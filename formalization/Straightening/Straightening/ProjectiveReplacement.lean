import Straightening.PresentationMap
import HigherToposTheory.Chapter4.StrictEnrichedChunkFamilies
import HigherToposTheory.Chapter4.SimplicialChunkFactorizations

/-!
# Cofibrant replacement of a whole family of restricted diagrams

Projective cofibrancy need not be preserved by restriction. Apply
an enriched factorization in the strict diagram category to the
empty coproduct map for the family. The resulting map is natural
on every Hom object.
-/

open CategoryTheory HomotopicalAlgebra MorphismProperty Opposite SSet HigherToposTheory
open HigherToposTheory.StrictSimplicialDiagrams HigherToposTheory.NativeCoherentOpposite
open HigherToposTheory.MarkedSimplicialPresheafDiagram
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Straightening.Strictification

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory absoluteModel strictModel
attribute [local instance] MarkedSSet.sharpOrdinaryEnrichment
attribute [local instance] sharpDiagramOrdinaryEnrichment Enriched.diagramModel

open Enriched

local instance : IsLocallyPresentable.{u} MarkedSSet.{u} := by
  obtain ⟨_, _, h, _⟩ := CatInfinityMarkedModel.exists_absoluteModelNerveIso.{u}
  exact h
local instance : IsSmall.{u} ambient.{u}.generators := ambient.small
local instance : IsSmall.{u} MarkedSSet.cofibrationGenerators.{u} :=
  MarkedCartesianExcellentModel.isSmall_cofibrationGenerators

local instance (B : SmallSimplicialCategory.{u}) :
    ModelCategory (EnrichedFunctorCategory SSet.{u} Bᵒᵖ MarkedSSet.{u}) := strictModel B

variable (B : SmallSimplicialCategory.{u})

def projectiveChunk : SimplicialChunk (⊤ : ObjectProperty (Raw B)) :=
  ⟨SimplicialArrowFactorization.projectiveChunkFactorizations MarkedSSet.sharpEnrichedTensors
    MarkedSSet.sharpEnrichedCotensors (O B) (projective B)
    MarkedSSet.cofibrationGenerators ambient.generators generators_rlp ambient.rlp,
    fun _ _ _ _ ↦ trivial⟩

open HigherToposTheory.EnrichedFunctorCategory in
theorem raw_replacement {J : Type (u+1)} [EnrichedCategory SSet.{u} J]
    (F : EnrichedFunctor SSet.{u} J (Raw B)) :
    ∃ (G : EnrichedFunctor SSet.{u} J (Raw B)) (p : ∀ x, G.obj x ⟶ F.obj x),
      (∀ x, IsCofibrant (G.obj x)) ∧
      (∀ x, trivialFibrations (Raw B) (p x)) ∧
      ∀ x y, G.map x y ≫ eHomWhiskerLeft SSet.{u} _ (p y) =
        F.map x y ≫ eHomWhiskerRight SSet.{u} (p x) _ := by
  obtain ⟨Z, _, hZ, _, ⟨p, hp⟩, -⟩ :=
    (projectiveChunk B).exists_bifibrantFamily (diagramTensors MarkedSSet.sharpEnrichedTensors)
      (diagramCotensors MarkedSSet.sharpEnrichedCotensors)
      (EnrichedFunctorCategory.of F) (fun _ ↦ trivial)
  exact ⟨Z.toEnrichedFunctor, EnrichedFunctorCategory.component p, fun x ↦ (hZ x).2, hp,
    EnrichedFunctorCategory.component_naturality p⟩

open MonoidalCategory

private theorem unit_compat {X Y : MarkedSimplicialPresheafDiagram B} (f : X ⟶ Y) :
    eHomEquiv SSet.{u} f = eHomEquiv SSet.{u} ((toEnrichedFunctorDiagram B).map f) := by
  apply diagramSharpMap_hom_ext
  intro x
  let E := toEnrichedFunctorDiagram B
  change diagramSharpMapUnitEquiv X Y f ≫ diagramSharpMapProj X Y x =
    eHomEquiv SSet.{u} (E.map f) ≫ EnrichedFunctorCategory.diagramEnrichedHomProjection
      (E.obj X).toEnrichedFunctor (E.obj Y).toEnrichedFunctor (op x)
  rw [diagramSharpMapUnitEquiv_proj, EnrichedFunctorCategory.diagram_eHomEquiv_π,
    toEnrichedFunctorDiagram_map_component]
  rfl

private theorem comp_compat (X Y Z : MarkedSimplicialPresheafDiagram B) :
    eComp SSet.{u} X Y Z = eComp SSet.{u}
      ((toEnrichedFunctorDiagram B).obj X) ((toEnrichedFunctorDiagram B).obj Y)
      ((toEnrichedFunctorDiagram B).obj Z) := by
  let E := toEnrichedFunctorDiagram B
  apply diagramSharpMap_hom_ext
  intro x
  exact (diagramSharpMapComp_proj X Y Z x).trans
    (EnrichedFunctorCategory.diagram_eComp_π (E.obj X) (E.obj Y) (E.obj Z) (op x)).symm

def toRaw : EnrichedFunctor SSet.{u} (MarkedSimplicialPresheafDiagram B) (Raw B) where
  obj := (toEnrichedFunctorDiagram B).obj
  map _ _ := 𝟙 _
  map_id X := by
    rw [Category.comp_id, ← eHomEquiv_id, ← eHomEquiv_id, unit_compat, CategoryTheory.Functor.map_id]
  map_comp X Y Z := by
    rw [Category.comp_id, id_tensorHom_id, Category.id_comp]
    exact comp_compat B X Y Z

private theorem post_compat {X Y Z : MarkedSimplicialPresheafDiagram B} (f : Y ⟶ Z) :
    eHomWhiskerLeft SSet.{u} X f = eHomWhiskerLeft SSet.{u}
      ((toEnrichedFunctorDiagram B).obj X) ((toEnrichedFunctorDiagram B).map f) := by
  unfold eHomWhiskerLeft
  rw [unit_compat, comp_compat]
  rfl

private theorem pre_compat {X Y Z : MarkedSimplicialPresheafDiagram B} (f : X ⟶ Y) :
    eHomWhiskerRight SSet.{u} f Z = eHomWhiskerRight SSet.{u}
      ((toEnrichedFunctorDiagram B).map f) ((toEnrichedFunctorDiagram B).obj Z) := by
  unfold eHomWhiskerRight
  rw [unit_compat, comp_compat]
  rfl

theorem factors {J : Type (u+1)} [EnrichedCategory SSet.{u} J]
    (G : EnrichedFunctor SSet.{u} J (Raw B)) :
    ∃ H : EnrichedFunctor SSet.{u} J (MarkedSimplicialPresheafDiagram B),
      H.comp SSet.{u} (toRaw B) = G := by
  have hObj : Function.Bijective (toRaw B).obj := objects_bijective
  exact (existsUnique_enrichedFactor (toRaw B) hObj.1 (fun x y ↦ by
    change IsIso (𝟙 (diagramSharpMap x y))
    infer_instance) G (fun j ↦ hObj.2 _)).exists

open CategoryTheory.Limits

variable (T : SSet.{u})

theorem trivial_image (X Y : Diagrams T) (f : X ⟶ Y) :
    trivialFibrations (Diagrams T) f ↔
      trivialFibrations (Raw (Label T)) ((toEnrichedFunctorDiagram _).map f) := by
  rw [trivialFibrations, (models T).diagFib, (models T).diagWeak, fibers, weaks]
  rfl

theorem cofibrant_image (X : Diagrams T) :
    IsCofibrant X ↔ IsCofibrant ((toEnrichedFunctorDiagram _).obj X) := by
  let E := toEnrichedFunctorDiagram (Label T)
  rw [isCofibrant_iff_of_isInitial (E.map (initial.to X))
    (IsInitial.isInitialObj E _ initialIsInitial), isCofibrant_iff, cofibration_iff,
    cofibration_iff, cofs]
  rfl

theorem enriched_replacement {J : Type (u+1)} [EnrichedCategory SSet.{u} J]
    (F : EnrichedFunctor SSet.{u} J (Diagrams T))
    (hF : ∀ x, IsFibrant (F.obj x)) :
    ∃ (Q : EnrichedFunctor SSet.{u} J (BifibrantObject (Diagrams T)))
      (q : ∀ x, (Q.obj x).obj ⟶ F.obj x),
      (∀ x, trivialFibrations (Diagrams T) (q x)) ∧
      ∀ x y, Q.map x y ≫ eHomWhiskerLeft SSet.{u} (Q.obj x).obj (q y) =
        F.map x y ≫ eHomWhiskerRight SSet.{u} (q x) (F.obj y) := by
  let E := toEnrichedFunctorDiagram (Label T)
  obtain ⟨G, p, hG, hp, hn⟩ := raw_replacement (Label T) (F.comp SSet.{u} (toRaw (Label T)))
  obtain ⟨H, rfl⟩ := factors (Label T) G
  let q (x : J) : H.obj x ⟶ F.obj x := E.preimage (p x)
  have qmap (x : J) : E.map (q x) = p x := E.map_preimage _
  have hq (x : J) : trivialFibrations (Diagrams T) (q x) := by
    rw [trivial_image, qmap]
    exact hp x
  have hH (x : J) : IsCofibrant (H.obj x) ∧ IsFibrant (H.obj x) := by
    let := hF x
    have : Fibration (q x) := (fibration_iff _).2 (hq x).1
    exact ⟨(cofibrant_image T _).2 (hG x), isFibrant_of_fibration (q x)⟩
  let Q : EnrichedFunctor SSet.{u} J (BifibrantObject (Diagrams T)) :=
    { obj x := ⟨H.obj x, hH x⟩
      map := H.map
      map_id := H.map_id
      map_comp := H.map_comp }
  refine ⟨Q, q, hq, ?_⟩
  intro x y
  change H.map x y ≫ eHomWhiskerLeft SSet.{u} (H.obj x) (q y) = _
  have h := hn x y
  change (H.map x y ≫ 𝟙 _) ≫ eHomWhiskerLeft SSet.{u} (E.obj (H.obj x)) (p y) =
    (F.map x y ≫ 𝟙 _) ≫ eHomWhiskerRight SSet.{u} (p x) (E.obj (F.obj y)) at h
  rw [Category.comp_id, Category.comp_id, ← qmap, ← qmap] at h
  rw [post_compat, pre_compat]
  exact h

end RSTT.Grothendieck.Straightening.Strictification
