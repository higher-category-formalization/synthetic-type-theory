import Straightening.Enriched
import Straightening.MarkedPullback

/-! Restriction of marked diagrams acts on sharp mapping spaces by
restricting the indexing objects of the enriched end. -/
open CategoryTheory Opposite MonoidalCategory MonoidalClosed
open SSet HigherToposTheory HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section
universe u
namespace RSTT.Grothendieck.Straightening.DiagramRestriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option maxRecDepth 5000

attribute [local instance] MarkedSSet.sharpOrdinaryEnrichment
attribute [local instance] sharpDiagramOrdinaryEnrichment

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (F G H : MarkedSimplicialPresheafDiagram D)

theorem restricted_map (x y : B) :
    (toEnrichedFunctor ((MarkedSimplicialPresheafDiagram.restrict i).obj F)).map (op y) (op x) =
      i.map x y ≫ (toEnrichedFunctor F).map (op (i.obj y)) (op (i.obj x)) := by
  apply (cancel_mono (MarkedSSet.sharpMapIncl (F.value (i.obj y)) (F.value (i.obj x)))).mp
  rw [Category.assoc,toEnrichedFunctor_map_incl]
  change _ ≫ MarkedSSet.sharpMapIncl (((MarkedSimplicialPresheafDiagram.restrict i).obj F).value y) (((MarkedSimplicialPresheafDiagram.restrict i).obj F).value x) = _
  rw [toEnrichedFunctor_map_incl]
  have h := SimplicialPresheafDiagram.restrictValueIso_action i F.diagram x y
  change _ ≫ 𝟙 _ = (i.map x y ⊗ₘ 𝟙 _) ≫ _ at h
  rw [Category.comp_id,tensorHom_id,SimplicialPresheaf.action,SimplicialPresheaf.action] at h
  apply uncurry_injective
  rw [uncurry_natural_left]
  apply (cancel_epi (β_ (x ⟶[SSet.{u}] y) (F.value (i.obj y)).obj).hom).mp
  refine h.trans ?_
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  rfl

private theorem precompose {L M V W X Y Z : SSet.{u}}
    (f : L ⟶ M) (g : M ⟶ V) (h : M ⟶ W) (a : X ⟶ Y) (b : X ⟶ Z)
    {U : SSet.{u}} (r : V ⊗ Z ⟶ U) (s : Y ⊗ W ⟶ U)
    (e : (β_ X M).hom ≫ (g ⊗ₘ b) ≫ r = (a ⊗ₘ h) ≫ s) :
    (β_ X L).hom ≫ ((f ≫ g) ⊗ₘ b) ≫ r = (a ⊗ₘ (f ≫ h)) ≫ s := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨k,m⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e d)
    (show (X ⊗ M).obj d from (k,f.app d m))

abbrev cone := EnrichedFunctorCategory.diagramEnrichedHomEquiv
  (toEnrichedFunctor F) (toEnrichedFunctor G) (diagramSharpMap F G) (𝟙 _)

def reduced : GradedNatTrans ((Center.ofBraided SSet.{u}).obj (diagramSharpMap F G))
    (toEnrichedFunctor ((MarkedSimplicialPresheafDiagram.restrict i).obj F)) (toEnrichedFunctor ((MarkedSimplicialPresheafDiagram.restrict i).obj G)) where
  app x := (cone F G).app (op (i.obj x.unop))
  naturality := by
    rintro ⟨y⟩ ⟨x⟩
    rw [restricted_map,restricted_map]
    have h := (cone F G).naturality (op (i.obj y)) (op (i.obj x))
    exact precompose (i.map x y)
      ((toEnrichedFunctor F).map (op (i.obj y)) (op (i.obj x)))
      ((toEnrichedFunctor G).map (op (i.obj y)) (op (i.obj x)))
      ((cone F G).app (op (i.obj y))) ((cone F G).app (op (i.obj x)))
      (eComp SSet.{u} (F.value (i.obj y)) (F.value (i.obj x)) (G.value (i.obj x)))
      (eComp SSet.{u} (F.value (i.obj y)) (G.value (i.obj y)) (G.value (i.obj x))) h

def map : diagramSharpMap F G ⟶ diagramSharpMap ((MarkedSimplicialPresheafDiagram.restrict i).obj F) ((MarkedSimplicialPresheafDiagram.restrict i).obj G) :=
  (EnrichedFunctorCategory.diagramEnrichedHomEquiv _ _ _).symm (reduced i F G)

theorem proj (x : B) :
    map i F G ≫ diagramSharpMapProj ((MarkedSimplicialPresheafDiagram.restrict i).obj F) ((MarkedSimplicialPresheafDiagram.restrict i).obj G) x =
      diagramSharpMapProj F G (i.obj x) := by
  have h := EnrichedFunctorCategory.diagramEnrichedHomEquiv_app
    (toEnrichedFunctor ((MarkedSimplicialPresheafDiagram.restrict i).obj F)) (toEnrichedFunctor ((MarkedSimplicialPresheafDiagram.restrict i).obj G)) (map i F G) (op x)
  unfold map at h
  rw [Equiv.apply_symm_apply] at h
  refine h.symm.trans ?_
  change (cone F G).app (op (i.obj x)) = _
  rw [cone,EnrichedFunctorCategory.diagramEnrichedHomEquiv_app,Category.id_comp]
  rfl


private theorem id_proj {L : SmallSimplicialCategory.{u}} (A : MarkedSimplicialPresheafDiagram L)
    (x : L) : eId SSet.{u} A ≫ diagramSharpMapProj A A x = eId SSet.{u} (A.value x) := by
  rw [← eHomEquiv_id]
  change diagramSharpMapUnitEquiv _ _ (𝟙 A) ≫ _ = _
  rw [diagramSharpMapUnitEquiv_proj]
  have e : component (𝟙 A) x = 𝟙 (A.value x) := by
    apply MarkedSSet.Hom.ext
    exact SimplicialPresheafDiagram.component_id _ _
  rw [e,eHomEquiv_id]

theorem map_id : eId SSet.{u} F ≫ map i F F = eId SSet.{u}
    ((MarkedSimplicialPresheafDiagram.restrict i).obj F) := by
  apply diagramSharpMap_hom_ext
  intro x
  rw [Category.assoc,proj,id_proj,id_proj]
  rfl

theorem map_comp : diagramSharpMapComp F G H ≫ map i F H =
    (map i F G ⊗ₘ map i G H) ≫
      diagramSharpMapComp ((MarkedSimplicialPresheafDiagram.restrict i).obj F)
        ((MarkedSimplicialPresheafDiagram.restrict i).obj G)
        ((MarkedSimplicialPresheafDiagram.restrict i).obj H) := by
  apply diagramSharpMap_hom_ext
  intro x
  rw [Category.assoc,proj,diagramSharpMapComp_proj,Category.assoc,diagramSharpMapComp_proj,
    tensorHom_comp_tensorHom_assoc,proj,proj]
  rfl

def functor : EnrichedFunctor SSet.{u} (MarkedSimplicialPresheafDiagram D)
    (MarkedSimplicialPresheafDiagram B) where
  obj := (MarkedSimplicialPresheafDiagram.restrict i).obj
  map := map i
  map_id := map_id i
  map_comp := map_comp i

end RSTT.Grothendieck.Straightening.DiagramRestriction
