import Straightening.PullbackFamily
import Straightening.PullbackComponent
import Straightening.Strength

/-!
# Base change on enriched unstraightening

The comparison intertwines all parameterized maps. The two projections of the
pullback detect the equality. The second records the base, and the first records
the family on the original base.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet HigherToposTheory
open HigherToposTheory.MarkedSSet HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section
universe u
namespace RSTT.Grothendieck.Straightening

attribute [local instance] sharpSliceOrdinaryEnrichment sharpDiagramOrdinaryEnrichment
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option maxRecDepth 5000

variable {S T K : SSet.{u}} (t : T ⟶ S)

private theorem family_eq {X Y : MarkedSSetOver S} {U V : MarkedSSetOver T}
    (u : U ⟶ SharpPullback.obj t X) (v : V ⟶ SharpPullback.obj t Y)
    (f : K ⟶ (sharpMapOver X Y : SSet.{u})) (g : K ⟶ (sharpMapOver U V : SSet.{u}))
    (h : (sharpMapOverEquiv K U V g).val ≫ v.left ≫ SharpPullback.first t Y =
      sharp.obj K ◁ (u.left ≫ SharpPullback.first t X) ≫ (sharpMapOverEquiv K X Y f).val) :
    (sharpMapOverEquiv K U V g).val ≫ v.left = sharp.obj K ◁ u.left ≫
      (sharpMapOverEquiv K _ _ (f ≫ SharpPullback.map t X Y)).val := by
  apply (SharpPullback.square t Y).hom_ext
  · rw [Category.assoc, h, Category.assoc, SharpPullback.family,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
  · rw [Category.assoc, Over.w, (sharpMapOverEquiv K U V g).property, Category.assoc,
      (sharpMapOverEquiv K _ _ _).property, ← Category.assoc, whiskerLeft_snd,
      Category.assoc, Over.w]

private theorem component_respects (F G : Enriched.Diagrams S)
    (a : K ⟶ diagramSharpMap F G) (x : Enriched.Label T) :
    (component (diagramSharpMapHomEquiv ((diagramPullback t).obj F) ((diagramPullback t).obj G)
      K (a ≫ (diagramPullback t).map F G)) x).hom =
    (component (diagramSharpMapHomEquiv F G K a) ((coherentRealization.map t).obj x)).hom := by
  rw [diagramSharpMapHomEquiv_component, diagramSharpMapHomEquiv_component,
    Category.assoc, diagramPullback_proj]
  rfl

private theorem un_map (A B : Enriched.Diagrams S) :
    (Enriched.unstraightening S).map A B =
      Parameter.enriched (𝟙 (coherentRealization.obj S)) A B := rfl

private theorem over_family {A B : MarkedSSetOver S}
    (a : K ⟶ (sharpMapOver A B : SSet.{u})) :
    (sharpTensorHomEquiv K A B a).left = (sharpMapOverEquiv K A B a).val := rfl

private theorem projection_component (F : Enriched.Diagrams S) :
    (BaseChange.projection t F).left = (pullbackIso t F).inv.left ≫
      SharpPullback.first t ((Enriched.unstraightening S).obj F) := rfl

theorem pullbackIso_inv_family (F G : Enriched.Diagrams S) {K : SSet.{u}}
    (a : K ⟶ diagramSharpMap F G) :
    (sharpMapOverEquiv K _ _ ((a ≫ (diagramPullback t).map F G) ≫
      (Enriched.unstraightening T).map ((diagramPullback t).obj F) ((diagramPullback t).obj G))).val ≫
        (pullbackIso t G).inv.left =
      sharp.obj K ◁ (pullbackIso t F).inv.left ≫
      (sharpMapOverEquiv K _ _ ((a ≫ (Enriched.unstraightening S).map F G) ≫
        (SharpPullback.allObjects t).map ((Enriched.unstraightening S).obj F)
          ((Enriched.unstraightening S).obj G))).val := by
  rw [un_map, un_map, SharpPullback.allObjects_map]
  let b : K ⟶ diagramSharpMap ((diagramPullback t).obj F) ((diagramPullback t).obj G) :=
    a ≫ (diagramPullback t).map F G
  let f := a ≫ Parameter.enriched (𝟙 (coherentRealization.obj S)) F G
  let g := b ≫ Parameter.enriched (𝟙 (coherentRealization.obj T)) _ _
  have p := BaseChange.project t a b (fun x => heq_of_eq (component_respects t F G a x))
  rw [over_family, over_family, projection_component, projection_component] at p
  exact family_eq t (X := (Enriched.unstraightening S).obj F) (Y := (Enriched.unstraightening S).obj G)
    (U := (Enriched.unstraightening T).obj ((diagramPullback t).obj F))
    (V := (Enriched.unstraightening T).obj ((diagramPullback t).obj G))
    (pullbackIso t F).inv (pullbackIso t G).inv f g p

end RSTT.Grothendieck.Straightening
