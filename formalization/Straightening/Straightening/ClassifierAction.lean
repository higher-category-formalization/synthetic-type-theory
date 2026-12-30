import Straightening.ClassifierSquare

/-! # Combining variation in the projective diagram and in the index -/

open CategoryTheory MonoidalCategory HomotopicalAlgebra Limits Opposite
  SSet HigherToposTheory
open HigherToposTheory.StrictSimplicialDiagrams HigherToposTheory.NativeCoherentOpposite
open HigherToposTheory.RestrictionEquivalence HigherToposTheory.MarkedSimplicialPresheafDiagram
open scoped Simplicial

noncomputable section
universe u
namespace RSTT.Grothendieck.Straightening.Strictification.Parametric
open Enriched
set_option backward.isDefEq.respectTransparency false
attribute [local instance] absoluteModel MarkedSSet.sharpOrdinaryEnrichment
attribute [local instance] sharpDiagramOrdinaryEnrichment diagramModel
attribute [local instance] uliftEnrichment prodEnrichment

variable {S T : SSet.{u}} (t : T ⟶ S) (Q : Replacement S T)
  (q : ∀ X, (Q.obj X).obj ⟶ (diagramPullback t).obj X.obj)

theorem right_square
    (Y : BifibrantObject (Diagrams S)) (x y : O (Label T)) :
    (toEnrichedFunctor (Q.obj Y).obj).map x y ≫
      eHomWhiskerLeft SSet.{u} ((Q.obj Y).obj.value x.unop) (component (q Y) y.unop) =
    ((idx t).map x y ≫ (toEnrichedFunctor Y.obj).map ((idx t).obj x) ((idx t).obj y)) ≫
      eHomWhiskerRight SSet.{u} (component (q Y) x.unop)
        (((diagramPullback t).obj Y.obj).value y.unop) := by
  have h := along (q Y) x y
  have w := DiagramRestriction.restricted_map (coherentRealization.map t) Y.obj y.unop x.unop
  change (toEnrichedFunctor ((diagramPullback t).obj Y.obj)).map x y =
    (idx t).map x y ≫ (toEnrichedFunctor Y.obj).map ((idx t).obj x) ((idx t).obj y) at w
  rw [w] at h
  exact h

def first (x y : Domain S T) :
    (x ⟶[SSet.{u}] y) ⟶ diagramSharpMap x.1.down.obj y.1.down.obj := prod.fst

def secondMap (x y : Domain S T) :
    (x ⟶[SSet.{u}] y) ⟶ (x.2 ⟶[SSet.{u}] y.2) := prod.snd

theorem lhs_map (x y : Domain S T) :
    (lhs Q).map x y =
      CartesianMonoidalCategory.lift
        (first x y ≫ Q.map x.1.down y.1.down ≫
          diagramSharpMapProj (Q.obj x.1.down).obj (Q.obj y.1.down).obj x.2.unop)
        (secondMap x y ≫ (toEnrichedFunctor (Q.obj y.1.down).obj).map x.2 y.2) ≫
      eComp SSet.{u} ((Q.obj x.1.down).obj.value x.2.unop)
        ((Q.obj y.1.down).obj.value x.2.unop) ((Q.obj y.1.down).obj.value y.2.unop) := by
  unfold lhs atPair
  rw [eval_action]
  congr 2

theorem rhs_map (x y : Domain S T) :
    (rhs t).map x y =
      CartesianMonoidalCategory.lift
        (first x y ≫ diagramSharpMapProj x.1.down.obj y.1.down.obj ((idx t).obj x.2).unop)
        (secondMap x y ≫ (idx t).map x.2 y.2 ≫
          (toEnrichedFunctor y.1.down.obj).map ((idx t).obj x.2) ((idx t).obj y.2)) ≫
      eComp SSet.{u} (x.1.down.obj.value ((idx t).obj x.2).unop)
        (y.1.down.obj.value ((idx t).obj x.2).unop) (y.1.down.obj.value ((idx t).obj y.2).unop) := by
  unfold rhs atPair
  rw [eval_action]
  congr 2

theorem point_natural
    (hn : ∀ X Y, Q.map X Y ≫ eHomWhiskerLeft SSet.{u} (Q.obj X).obj (q Y) =
      (diagramPullback t).map X.obj Y.obj ≫ eHomWhiskerRight SSet.{u} (q X) ((diagramPullback t).obj Y.obj))
    (x y : Domain S T) :
    (lhs Q).map x y ≫ eHomWhiskerLeft SSet.{u} ((lhs Q).obj x).obj (pointMap t Q q y) =
      (rhs t).map x y ≫ eHomWhiskerRight SSet.{u} (pointMap t Q q x) ((rhs t).obj y).obj := by
  rw [lhs_map, rhs_map, Category.assoc, Category.assoc]
  exact combine (first x y) (secondMap x y)
    (component (q x.1.down) x.2.unop) (component (q y.1.down) x.2.unop)
    (component (q y.1.down) y.2.unop)
    (Q.map x.1.down y.1.down ≫ diagramSharpMapProj (Q.obj x.1.down).obj
      (Q.obj y.1.down).obj x.2.unop)
    ((toEnrichedFunctor (Q.obj y.1.down).obj).map x.2 y.2)
    (diagramSharpMapProj x.1.down.obj y.1.down.obj ((idx t).obj x.2).unop)
    ((idx t).map x.2 y.2 ≫ (toEnrichedFunctor y.1.down.obj).map ((idx t).obj x.2) ((idx t).obj y.2))
    (left_square t Q q hn x.1.down y.1.down x.2.unop) (right_square t Q q y.1.down x.2 y.2)

end RSTT.Grothendieck.Straightening.Strictification.Parametric
