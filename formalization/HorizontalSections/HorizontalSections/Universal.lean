import HorizontalSections.Change

/-! The undercategory theorem for arbitrary left fibrations, proved by
interpreting §9 and then changing the base by a genuine isomorphism. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.HorizontalSections
open YonedaBridge
open ReedySliceRestriction
open CartesianMonoidalCategory MonoidalClosed
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500
open Simplicial.SpaceBridge Simplicial.Split Simplicial.Split.Representable
variable {B E : SSet.{u}} [B.Quasicategory] {p : E ⟶ B}

theorem at_source (hp : leftFibrations p) (a : Vertex (N.obj B)) :
    W (sectionSpaceRestriction (pin (pointUndercategoryIdentity (source a))) p
      (joinExtensionsProjection (pin (source a)) ≫ coherentNerveCompRowZeroIso.hom.app B)) := by
  have h := row_weak hp a
  have idrow : rowZero.map (covariantRepresentableIdentityMap (N.obj B) a) ≫ (rowIso a).hom =
      pin (pointUndercategoryIdentity (source a)) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,Pair.point_row,covariantRepresentableIdentityMap,
      Equiv.apply_symm_apply,row_unit,SSet.yonedaEquiv_const]
  rw [← idrow,← earlier,← Category.assoc,row_proj]
  exact h

theorem join (hp : leftFibrations p) (x : B _⦋0⦌) :
    W (sectionSpaceRestriction (pin (pointUndercategoryIdentity x)) p
      (joinExtensionsProjection (pin x))) := by
  let e : rowZero.obj (N.obj B) ≅ B := coherentNerveCompRowZeroIso.app B
  let a : Vertex (N.obj B) := e.inv.app (op ⦋0⦌) x
  have h : x = e.hom.app (op ⦋0⦌) (source a) := by
    rw [source_eq]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) x).symm
  rw [h,← ident e (source a),← earlier,proj]
  exact at_source hp a

end
end RSTT.HorizontalSections
