import Straightening.ClassifierPair
import Straightening.DiagramPullback
import HigherToposTheory.Chapter3.EnrichedModel.ChunkPathCategory

/-! # The enriched comparison square for evaluation -/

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

section Components
variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B)
  {G H : MarkedSimplicialPresheafDiagram B}

theorem post_proj (q : G ⟶ H) (x : B) :
    eHomWhiskerLeft SSet.{u} F q ≫ diagramSharpMapProj F H x =
    diagramSharpMapProj F G x ≫ eHomWhiskerLeft SSet.{u} (F.value x) (component q x) := by
  unfold eHomWhiskerLeft
  change (_ ≫ _ ◁ diagramSharpMapUnitEquiv G H q ≫ diagramSharpMapComp F G H) ≫ _ = _
  rw [Category.assoc, Category.assoc, diagramSharpMapComp_proj,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    diagramSharpMapUnitEquiv_proj, tensorHom_def]
  erw [rightUnitor_inv_naturality_assoc, Category.assoc]
  rfl

theorem pre_proj (q : G ⟶ H) (x : B) :
    eHomWhiskerRight SSet.{u} q F ≫ diagramSharpMapProj G F x =
    diagramSharpMapProj H F x ≫ eHomWhiskerRight SSet.{u} (component q x) (F.value x) := by
  unfold eHomWhiskerRight
  change (_ ≫ diagramSharpMapUnitEquiv G H q ▷ _ ≫ diagramSharpMapComp G H F) ≫ _ = _
  rw [Category.assoc, Category.assoc, diagramSharpMapComp_proj,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    diagramSharpMapUnitEquiv_proj, tensorHom_def']
  erw [leftUnitor_inv_naturality_assoc, Category.assoc]
  rfl

theorem along (q : G ⟶ H) (x y : Bᵒᵖ) :
    (toEnrichedFunctor G).map x y ≫
        eHomWhiskerLeft SSet.{u} (G.value x.unop) (component q y.unop) =
      (toEnrichedFunctor H).map x y ≫
        eHomWhiskerRight SSet.{u} (component q x.unop) (H.value y.unop) := by
  have h := EnrichedFunctorCategory.component_naturality ((toEnrichedFunctorDiagram B).map q) x y
  rw [toEnrichedFunctorDiagram_map_component, toEnrichedFunctorDiagram_map_component] at h
  exact h
end Components

section Combine

variable {V : Type (u+1)} [Category.{u} V] [EnrichedOrdinaryCategory SSet.{u} V]

theorem combine {K L M : SSet.{u}} {X Y Z X' Y' Z' : V}
    (p : M ⟶ K) (r : M ⟶ L)
    (f : X ⟶ X') (g : Y ⟶ Y') (k : Z ⟶ Z')
    (a : K ⟶ (X ⟶[SSet.{u}] Y)) (b : L ⟶ (Y ⟶[SSet.{u}] Z))
    (a' : K ⟶ (X' ⟶[SSet.{u}] Y')) (b' : L ⟶ (Y' ⟶[SSet.{u}] Z'))
    (ha : a ≫ eHomWhiskerLeft SSet.{u} X g = a' ≫ eHomWhiskerRight SSet.{u} f Y')
    (hb : b ≫ eHomWhiskerLeft SSet.{u} Y k = b' ≫ eHomWhiskerRight SSet.{u} g Z') :
    CartesianMonoidalCategory.lift (p ≫ a) (r ≫ b) ≫
        eComp SSet.{u} X Y Z ≫ eHomWhiskerLeft SSet.{u} X k =
      CartesianMonoidalCategory.lift (p ≫ a') (r ≫ b') ≫
        eComp SSet.{u} X' Y' Z' ≫ eHomWhiskerRight SSet.{u} f Z' := by
  have h := EnrichedModel.compose_naturality SSet.{u} f g k a b a' b' ha hb
  have H := congrArg (CartesianMonoidalCategory.lift p r ≫ ·) h
  rwa [← Category.assoc, ← Category.assoc _ (a' ⊗ₘ b'), CartesianMonoidalCategory.lift_map,
    CartesianMonoidalCategory.lift_map] at H

end Combine

variable {S T U : SSet.{u}}

section Generic
variable {C : SmallSimplicialCategory.{u}} {A : Type (u+1)} [Category.{u} A]
  [EnrichedOrdinaryCategory SSet.{u} A]
  {P : ObjectProperty (EnrichedFunctorCategory SSet.{u} C A)} {W : ObjectProperty A}
  (h : ∀ (F : P.FullSubcategory) (X : C), W (F.obj.toEnrichedFunctor.obj X))
  {J : Type (u+1)} [EnrichedCategory SSet.{u} J]

theorem eval_action (α : EnrichedFunctor SSet.{u} J P.FullSubcategory)
    (β : EnrichedFunctor SSet.{u} J C) (x y : J) :
    (StrictSimplicialDiagrams.evaluate C P W h α β).map x y =
      CartesianMonoidalCategory.lift
        (α.map x y ≫ EnrichedFunctorCategory.diagramEnrichedHomProjection
            (α.obj x).obj.toEnrichedFunctor (α.obj y).obj.toEnrichedFunctor (β.obj x))
        (β.map x y ≫ (α.obj y).obj.toEnrichedFunctor.map (β.obj x) (β.obj y)) ≫
        eComp SSet.{u} ((α.obj x).obj.toEnrichedFunctor.obj (β.obj x))
          ((α.obj y).obj.toEnrichedFunctor.obj (β.obj x))
          ((α.obj y).obj.toEnrichedFunctor.obj (β.obj y)) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  exact fun z => evaluate_map_app C P W h α β x y n z

end Generic

variable (t : T ⟶ S) (Q : Replacement S T)
  (q : ∀ X, (Q.obj X).obj ⟶ (diagramPullback t).obj X.obj)

abbrev pointMap (x : Domain S T) :
    ((lhs Q).obj x).obj ⟶ ((rhs t).obj x).obj :=
  component (q x.1.down) x.2.unop

theorem point_weak (hq : ∀ X, trivialFibrations (Diagrams T) (q X)) (x : Domain S T) :
    WeakEquivalence (pointMap t Q q x) := by
  have w := (hq x.1.down).2
  rw [(models T).diagWeak] at w
  rw [weakEquivalence_iff, ambient.weak]
  exact w x.2.unop

theorem left_square
    (hn : ∀ X Y, Q.map X Y ≫ eHomWhiskerLeft SSet.{u} (Q.obj X).obj (q Y) =
      (diagramPullback t).map X.obj Y.obj ≫ eHomWhiskerRight SSet.{u} (q X) ((diagramPullback t).obj Y.obj))
    (X Y : BifibrantObject (Diagrams S)) (z : Label T) :
    (Q.map X Y ≫ diagramSharpMapProj (Q.obj X).obj (Q.obj Y).obj z) ≫
      eHomWhiskerLeft SSet.{u} ((Q.obj X).obj.value z) (component (q Y) z) =
    diagramSharpMapProj X.obj Y.obj ((coherentRealization.map t).obj z) ≫
      eHomWhiskerRight SSet.{u} (component (q X) z) (((diagramPullback t).obj Y.obj).value z) := by
  have h := congrArg (· ≫ diagramSharpMapProj (Q.obj X).obj ((diagramPullback t).obj Y.obj) z)
    (hn X Y)
  rw [Category.assoc, Category.assoc, post_proj, pre_proj, ← Category.assoc,
    ← Category.assoc, diagramPullback_proj] at h
  exact h

end RSTT.Grothendieck.Straightening.Strictification.Parametric
