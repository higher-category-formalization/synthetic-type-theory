import Straightening.Factor
import Straightening.LiftedUniversal
import Straightening.Equivalence
import Straightening.Bridge
import HigherToposTheory.Chapter6.CartesianClassifierUniqueness

/-!
# Geometry of the comparison span

A vertex of the projective presentation determines a universal
pullback up to an isomorphism after changing universe. The pointwise
opposite equivalence then restores the covariant code up to homotopy.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalClosed
  Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Straightening.Strictification

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory
attribute [local instance] MarkedSSet.sharpSliceOrdinaryEnrichment
attribute [local instance] MarkedSimplicialPresheafDiagram.sharpDiagramOrdinaryEnrichment
attribute [local instance] Enriched.sliceModel Enriched.diagramModel

open Enriched Lifted

variable (S : SSet.{u})

private theorem whisker {X Y A C : SSet.{u}} (t : Y ⟶ X) (f : A ⟶ C)
    (z : (functorSimplicialSet X A) _⦋0⦌) :
    functorSimplicialSetVertexEquiv Y C
      (((pre t).app A ≫ (ihom Y).map f).app (op ⦋0⦌) z) =
      (t ≫ functorSimplicialSetVertexEquiv X A z) ≫ f := by
  rfl

theorem classified (D : BifibrantObject (Diagrams S)) :
    ClassifiesCartesianFibration (Image D).hom.hom
      (Lifted.code (𝟙 (Label S)) (index S D)) := by
  have h : IsCartesianFibration (Image D).hom.hom := (image_fibrant D).exists_eq_natural.choose
  let e := (index_evaluates S D).universalIso (𝟙 (Label S))
  exact ⟨h, CartesianFibrationsEquivalent.of_iso ((Over.forget _).mapIso e) (Over.w e.hom)⟩

abbrev classifiedDiagram (D : BifibrantObject (Diagrams S)) :=
  functorSimplicialSetVertexEquiv _ _ ((classifier S).app (op ⦋0⦌) (input S D))

theorem reverse_classifier (D : BifibrantObject (Diagrams S)) :
    opFunctor.map (classifiedDiagram S D) ≫ catInfinity.oppositeIso.hom =
      (opFunctorCompOpFunctorIso.app (lift.obj S)).hom ≫
      Lifted.code (𝟙 (Label S)) (index S D) := by
  unfold classifiedDiagram Lifted.code
  rw [classifier_vertex, high_eq, simplicialNerveFunctor.map_comp, Category.assoc,
    ← factor_nerve, Adjunction.homEquiv_apply, simplicialNerveFunctor.map_id]
  erw [Category.comp_id]
  have h := reverse_unit S (factor (raised S D))
  simp only [unitLift, Category.assoc] at h
  exact h

theorem geometric (D : BifibrantObject (Diagrams S.op)) :
    ClassifiesCartesianFibration (Image D).hom.hom
      (Diagram.code (functorSimplicialSetVertexEquiv _ _
        ((covariant S).app (op ⦋0⦌) (input S.op D)))) := by
  let t := lift.map (opFunctorCompOpFunctorIso.app S).inv
  let G := classifiedDiagram S.op D
  have h : opFunctor.map t ≫ (opFunctorCompOpFunctorIso.app (lift.obj S.op)).hom =
      𝟙 (lift.obj S.op) := by
    ext
    rfl
  have v : functorSimplicialSetVertexEquiv _ _ ((covariant S).app (op ⦋0⦌) (input S.op D)) =
      (t ≫ G) ≫ catInfinityOpposite := whisker t catInfinityOpposite
        ((classifier S.op).app (op ⦋0⦌) (input S.op D))
  rw [v]
  apply (classified S.op D).of_areHomotopic
  have e := (Diagram.recover (t ≫ G)).op.symm.comp_right catInfinity.oppositeIso.hom
  rw [opFunctor.map_comp t G, Category.assoc, reverse_classifier, ← Category.assoc, h] at e
  erw [Category.id_comp] at e
  exact e

end RSTT.Grothendieck.Straightening.Strictification
