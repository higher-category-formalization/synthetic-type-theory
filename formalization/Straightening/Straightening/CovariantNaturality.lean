import Straightening.RealizeRestriction
import Straightening.ClassifierNaturality

/-! # Compatibility of rectification with restriction -/

open CategoryTheory HomotopicalAlgebra MonoidalClosed SSet HigherToposTheory
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Straightening

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Enriched.diagramModel Enriched.sliceModel presentation_quasicategory
attribute [local instance] funCat_quasicategory cocart_quasicategory
attribute [local instance] MarkedSimplicialPresheafDiagram.sharpDiagramOrdinaryEnrichment

open Enriched Strictification Strictification.Parametric

variable {S T : SSet.{u}} (t : T ⟶ S)

/-- Correction for reversing the base and each fiber. -/
def correction (S : SSet.{u}) :=
  (pre (lift.map (opFunctorCompOpFunctorIso.app S).inv)).app catInfinity ≫
    (ihom (lift.obj S)).map catInfinityOpposite

theorem correction_naturality :
    (pre (lift.map (opFunctor.map (opFunctor.map t)))).app catInfinity ≫ correction T =
      correction S ≫ restrict t := by
  have h : (opFunctorCompOpFunctorIso.app T).inv ≫ opFunctor.map (opFunctor.map t) =
      t ≫ (opFunctorCompOpFunctorIso.app S).inv :=
    (opFunctorCompOpFunctorIso.inv.naturality t).symm
  have k := congrArg (fun p => (pre (lift.map p)).app catInfinity) h
  simp only [lift.map_comp, pre_map, NatTrans.comp_app] at k
  unfold correction restrict
  rw [Category.assoc, (pre (lift.map t)).naturality catInfinityOpposite, ← Category.assoc,
    ← Category.assoc, k]

section Square
variable (Q : Replacement S.op T.op)
    (q : ∀ x, (Q.obj x).obj ⟶ (diagramPullback (opFunctor.map t)).obj x.obj)
    (hq : ∀ x, trivialFibrations (Diagrams T.op) (q x))
    (hn : ∀ x y, Q.map x y ≫ eHomWhiskerLeft SSet.{u} (Q.obj x).obj (q y) =
      (diagramPullback (opFunctor.map t)).map x.obj y.obj ≫
        eHomWhiskerRight SSet.{u} (q x) ((diagramPullback (opFunctor.map t)).obj y.obj))

include hq hn

theorem covariant_naturality :
    AreHomotopic (mapPresentation Q ≫ covariant T) (covariant S ≫ restrict t) := by
  have h := (classifier_naturality (opFunctor.map t) Q q hq hn).comp_right (correction T)
  rw [Category.assoc, Category.assoc, correction_naturality, ← Category.assoc _ (correction S)] at h
  exact h

theorem rectify_naturality :
    AreHomotopic ((rectify S).map ≫ mapPresentation Q) (restrict t ≫ (rectify T).map) := by
  have h := ((covariant_naturality t Q q hq hn).comp_right (rectify T).map).comp_left (rectify S).map
  have a := ((rectify T).unit.comp_left (mapPresentation Q)).comp_left (rectify S).map
  have b := (rectify S).counit.comp_right (restrict t ≫ (rectify T).map)
  simp only [Category.assoc, Category.comp_id, Category.id_comp] at a h b
  exact a.symm.trans (h.trans b)

end Square

/-- Restriction of diagrams in the presentation computes true
precomposition, including when the restriction fails to preserve
projective cofibrancy. -/
theorem realize_restriction :
    AreHomotopic
      ((rectify S).map ≫ simplicialNerveFunctor.map
        (liftBifibrant (restrictedUnstraightening (opFunctor.map t))))
      (restrict t ≫ unstraightenFunctor T) := by
  obtain ⟨Q, q, hq, hn⟩ := replacement (opFunctor.map t)
  have h := (restricted_comparison (opFunctor.map t) Q q hq hn).comp_left (rectify S).map
  have k := (rectify_naturality t Q q hq hn).comp_right (realize T)
  rw [Category.assoc, Category.assoc] at k
  exact h.symm.trans k

end RSTT.Grothendieck.Straightening
