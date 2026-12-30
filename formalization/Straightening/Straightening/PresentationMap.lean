import Straightening.Equivalence

/-! # Induced maps on the projective presentations -/

open CategoryTheory HomotopicalAlgebra SSet HigherToposTheory
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Straightening

attribute [local instance] Enriched.diagramModel
attribute [local instance] MarkedSimplicialPresheafDiagram.sharpDiagramOrdinaryEnrichment
attribute [local instance] uliftEnrichment

open Enriched Strictification

section Generic

variable {A B : Type (u+1)} [Category.{u} A] [Category.{u} B] [ModelCategory A] [ModelCategory B]
    [EnrichedCategory SSet.{u} A] [EnrichedCategory SSet.{u} B]
    (F : EnrichedFunctor SSet.{u} (BifibrantObject A) (BifibrantObject B))

def relabelBifibrant : EnrichedFunctor SSet.{u} (ULift.{u+1} (BifibrantObject A))
    (ULift.{u+1} (BifibrantObject B)) where
  obj x := ULift.up (F.obj x.down)
  map x y := F.map x.down y.down
  map_id x := F.map_id x.down
  map_comp x y z := F.map_comp x.down y.down z.down

def liftBifibrant : bifibrantSimplicialCategory.{u,u+1,u,u+1} A ⟶
    bifibrantSimplicialCategory.{u,u+1,u,u+1} B :=
  simplicialEnrichmentULiftMap.{u,u+1} (ULift.{u+1} (BifibrantObject A))
    (D := ULift.{u+1} (BifibrantObject B)) (relabelBifibrant F)

end Generic

def mapPresentation {S T : SSet.{u}}
    (Q : EnrichedFunctor SSet.{u} (BifibrantObject (Diagrams S)) (BifibrantObject (Diagrams T))) :
    Presentation S ⟶ Presentation T :=
  simplicialNerveFunctor.map (liftBifibrant (A := Diagrams S) (B := Diagrams T) Q)

end RSTT.Grothendieck.Straightening
