module
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import all LeanFormalizations.Quasicategories.CylinderMappingFiberKan

/-!
# Deformation over a base

Use the boundary family of CylinderMappingFiberKan to solve its
relative extension problem over a simplicial set. The base need not be Kan.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen
namespace RSTT.Triangulated.SmallTest
universe u
set_option backward.isDefEq.respectTransparency false

public theorem deformation {X Z Y : SSet.{u}} (i : X ⟶ Z) (p : X ⟶ Y) (q : Z ⟶ Y)
    (hi : anodyneExtensions i) (hp : modelCategoryQuillen.J.rlp p)
    (hq : modelCategoryQuillen.J.rlp q) (h : i ≫ q = p) :
    ∃ (r : Z ⟶ X) (H : Z ⊗ Δ[1] ⟶ Z),
      i ≫ r = 𝟙 X ∧ ι₀ ≫ H = r ≫ i ∧ ι₁ ≫ H = 𝟙 Z ∧
      (i ▷ Δ[1]) ≫ H = fst X Δ[1] ≫ i := by
  have sq : CommSq (𝟙 X) i p q := ⟨by rw [Category.id_comp,h]⟩
  have := (hi _ hp).sq_hasLift sq
  let r := sq.lift
  have lhs : i ≫ r ≫ i = i := by rw [← Category.assoc, sq.fac_left, Category.id_comp]
  have rhs : (r ≫ i) ≫ q = q := by rw [Category.assoc,h,sq.fac_right]
  let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i (boundary 1).ι
  let e := boundaryOneFamily (r ≫ i) (𝟙 Z)
  let d := fst X (Δ[1] : SSet.{u}) ≫ i
  have w : i ▷ (∂Δ[1] : SSet.{u}) ≫ e = X ◁ (boundary 1).ι ≫ d := by
    apply SSet.hom_ext; intro a
    apply ConcreteCategory.hom_ext
    rintro ⟨x,t⟩
    change (if stdSimplex.asOrderHom t.1 0 = 0 then (i ≫ r ≫ i).app a x else i.app a x) = i.app a x
    rw [lhs,ite_self]
  let f := pp.isPushout.desc e d w
  have s : CommSq f pp.ι q (fst Z Δ[1] ≫ q) := by
    constructor
    apply pp.isPushout.hom_ext
    · unfold f
      rw [← Category.assoc, pp.isPushout.inl_desc, ← Category.assoc pp.inl, pp.inl_ι]
      apply SSet.hom_ext; intro a
      apply ConcreteCategory.hom_ext
      rintro ⟨z,t⟩
      change q.app a (if stdSimplex.asOrderHom t.1 0 = 0 then (r ≫ i).app a z else z) = q.app a z
      split
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app rhs a) z
      · rfl
    · unfold f
      rw [← Category.assoc, pp.isPushout.inr_desc, ← Category.assoc pp.inr, pp.inr_ι]
      change (fst X Δ[1] ≫ i) ≫ q = (i ▷ Δ[1]) ≫ fst Z Δ[1] ≫ q
      rw [Category.assoc,whiskerRight_fst_assoc]
  have := (anodyneExtensions_pushoutObjObjι' pp hi q hq).sq_hasLift s
  have k : Z ◁ (boundary 1).ι ≫ s.lift = e := by
    change ((curriedTensor SSet.{u}).obj Z).map (boundary 1).ι ≫ s.lift = e
    rw [← pp.inl_ι,Category.assoc,s.fac_left]
    exact pp.isPushout.inl_desc _ _ _
  have atEnd (b : Fin 2) :
      lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm b)) ≫ s.lift =
        if b = 0 then r ≫ i else 𝟙 Z := by
    apply SSet.hom_ext; intro a
    apply ConcreteCategory.hom_ext; intro z
    let v : (Z ⊗ (∂Δ[1] : SSet.{u})).obj a := (z,boundaryEndpointSimplex b)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app k a) v).trans
      (boundaryOneFamily_app_endpoint _ _ b z)
  refine ⟨r,s.lift,sq.fac_left,atEnd 0,atEnd 1,?_⟩
  change ((curriedTensor SSet.{u}).map i).app Δ[1] ≫ s.lift = d
  rw [← pp.inr_ι,Category.assoc,s.fac_left]
  exact pp.isPushout.inr_desc _ _ _

end RSTT.Triangulated.SmallTest
