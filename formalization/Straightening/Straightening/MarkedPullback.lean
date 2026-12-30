import Straightening.BaseChange
import Straightening.PresentationMap
import Straightening.SharpPullback

/-!
# The nerve of literal marked pullback

Every map on the sharp Hom objects is restriction of marked families.
The vertex comparison with the transported functor comes with two
strong homotopies over the new base.
-/

open CategoryTheory HomotopicalAlgebra Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Straightening

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory
attribute [local instance] Enriched.sliceModel uliftEnrichment

open Enriched MarkedSSet

variable {S T : SSet.{u}} (t : T ⟶ S)

private theorem preserves (X : BifibrantObject (MarkedSSetOver S)) :
    IsCofibrant (SharpPullback.obj t X.obj) ∧ IsFibrant (SharpPullback.obj t X.obj) :=
  ⟨isCofibrant_markedSSetOver T (models T).sliceCof _,
    slice_fibrant (models T).sliceCof (models T).sliceWeak
      (pullback_fibrant _ (slice_cartesian X.obj))⟩

private theorem preserves_all (X : BifibrantObject (MarkedSSetOver S)) :
    IsCofibrant ((SharpPullback.allObjects t).obj X.obj) ∧
    IsFibrant ((SharpPullback.allObjects t).obj X.obj) := by
  rw [SharpPullback.allObjects_obj]
  exact preserves t X

private def restrictAll {A B : Type (u+1)} [Category.{u} A] [Category.{u} B]
    [ModelCategory A] [ModelCategory B] [EnrichedCategory SSet.{u} A]
    [EnrichedCategory SSet.{u} B] (F : EnrichedFunctor SSet.{u} A B)
    (h : ∀ X : BifibrantObject A, IsCofibrant (F.obj X.obj) ∧ IsFibrant (F.obj X.obj)) :
    EnrichedFunctor SSet.{u} (BifibrantObject A) (BifibrantObject B) where
  obj X := ⟨F.obj X.obj, h X⟩
  map X Y := F.map X.obj Y.obj
  map_id X := F.map_id X.obj
  map_comp X Y Z := F.map_comp X.obj Y.obj Z.obj

def onMarked : EnrichedFunctor SSet.{u} (BifibrantObject (MarkedSSetOver S))
    (BifibrantObject (MarkedSSetOver T)) :=
  restrictAll (A := MarkedSSetOver S) (B := MarkedSSetOver T)
    (SharpPullback.allObjects t) (preserves_all t)

abbrev MarkedCategory (S : SSet.{u}) :=
  bifibrantSimplicialCategory.{u,u+1,u,u+1} (MarkedSSetOver S.op)

def raisedPullback : MarkedCategory S ⟶ MarkedCategory T :=
  liftBifibrant (A := MarkedSSetOver S.op) (B := MarkedSSetOver T.op)
    (onMarked (opFunctor.map t))

theorem raisedPullback_map (X Y : MarkedCategory S) :
    (raisedPullback t).map X Y =
      lift.map (SharpPullback.map (opFunctor.map t) X.down.obj Y.down.obj) := rfl

/-- The simplicial map on all coherent nerve simplices. -/
def markedPullback : Cocart S ⟶ Cocart T :=
  simplicialNerveFunctor.map (raisedPullback t)

variable (v : (Cocart S) _⦋0⦌)

theorem markedPullback_vertex :
    atVertex ((markedPullback t).app (op ⦋0⦌) v) =
      (Over.pullback (sharp.map (opFunctor.map t))).obj (atVertex v) :=
  congrArg (fun X : MarkedCategory T ↦ X.down.obj)
    (coherentNerveVertexEquiv_naturality (raisedPullback t) v)

/-- The marked pullback is classified by precomposition of the
straightened diagram. -/
theorem markedPullback_classifies :
    ClassifiesCartesianFibration (projection T ((markedPullback t).app (op ⦋0⦌) v))
      (Diagram.code (lift.map t ≫ straightened v)) := by
  have h : CartesianFibrationsEquivalent
      (projection T ((markedPullback t).app (op ⦋0⦌) v))
      (projection T ((reindex t).app (op ⦋0⦌) v)) := by
    apply (vertex_marked_iff (fibrant_atVertex _) (fibrant_atVertex _)).2
    rw [markedPullback_vertex]
    exact reindex_marked t v
  rw [reindex_vertex] at h
  exact (result_classifies T _).of_cartesianFibrationsEquivalent
    (fibrant_atVertex _).exists_eq_natural.choose h

/-- These are comparisons at an arbitrary vertex. The two strong
homotopies are in the marked slice over the opposite of T. -/
theorem pullback_comparison :
    let X := atVertex ((markedPullback t).app (op ⦋0⦌) v)
    let Y := atVertex ((reindex t).app (op ⦋0⦌) v)
    ∃ (f : X ⟶ Y) (g : Y ⟶ X), StronglyHomotopic (f ≫ g) (𝟙 _) ∧
      StronglyHomotopic (g ≫ f) (𝟙 _) := by
  apply strong_comparison (fibrant_atVertex _) (fibrant_atVertex _)
  rw [markedPullback_vertex]
  exact reindex_marked t v

end RSTT.Grothendieck.Straightening
