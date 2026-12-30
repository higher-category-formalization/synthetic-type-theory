import HigherToposTheory.Chapter2.NerveCartesianFibrations
import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter2.NerveSimplices

/-!
# CoCartesian edges of ordinary nerves

Reverse ordinal strings explicitly. Transport the Cartesian-edge test along
the resulting isomorphism and use the HCFP theorem for ordinary nerves.
-/

namespace RSTT.FinLifts

open CategoryTheory Opposite HigherToposTheory HigherToposTheory.NerveSimplices
open scoped _root_.Simplicial
noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u
variable {C D : Type u} [SmallCategory C] [SmallCategory D]

namespace Reversal

def rev (n : ℕ) : Fin (n+1) ⥤ (Fin (n+1))ᵒᵖ where
  obj i := op i.rev
  map f := (homOfLE (Fin.rev_le_rev.mpr (leOfHom f))).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem twice (n : ℕ) : rev n ⋙ (rev n).leftOp = 𝟭 _ := by
  apply CategoryTheory.Functor.ext (fun i => Fin.rev_rev i)

def flip (C : Type u) [SmallCategory C] (n : ℕ) :
    ComposableArrows C n ≃ ComposableArrows Cᵒᵖ n where
  toFun F := rev n ⋙ F.op
  invFun G := rev n ⋙ G.leftOp
  left_inv F := by
    change (rev n ⋙ (rev n).leftOp) ⋙ F = F
    rw [twice]
    rfl
  right_inv G := by
    change (rev n ⋙ (rev n).leftOp) ⋙ G = G
    rw [twice]
    rfl

theorem natural {a b : SimplexCategory} (f : a ⟶ b) :
    rev a.len ⋙ (SimplexCategory.toCat.map (SimplexCategory.rev.map f)).toFunctor.op =
      (SimplexCategory.toCat.map f).toFunctor ⋙ rev b.len := by
  apply CategoryTheory.Functor.ext
    (fun i => congrArg (fun k => op (f.toOrderHom k).rev) (Fin.rev_rev i))

/-- The opposite simplicial set of a nerve is the nerve of the opposite category. -/
def iso (C : Type u) [SmallCategory C] : (nerve C).op ≅ nerve Cᵒᵖ :=
  NatIso.ofComponents
    (fun n => (SSet.opObjEquiv.trans (flip C n.unop.len)).toIso)
    (by
      intro a b f
      apply ConcreteCategory.hom_ext
      intro x
      exact congrArg (fun G => G ⋙ (SSet.opObjEquiv x).op) (natural f.unop))

theorem square (F : C ⥤ D) :
    (iso C).hom ≫ nerveMap F.op = SSet.opFunctor.map (nerveMap F) ≫ (iso D).hom := rfl

theorem edge_op {x y : C} (f : x ⟶ y) :
    LeanFormalizations.Quasicategories.opEdgeMap (edge f) ≫ (iso C).hom = edge f.op := by
  apply SSet.yonedaEquiv.injective
  have h : SSet.opObjEquiv.{u} (SSet.yonedaEquiv (SSet.stdSimplex.opIso ⦋1⦌).inv) =
      SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  change SSet.yonedaEquiv (((SSet.stdSimplex.opIso ⦋1⦌).inv ≫
    SSet.opFunctor.map (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f))) ≫ (iso C).hom) =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f.op))
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.opFunctor_map, h,
    SSet.yonedaEquiv_symm_app, Equiv.apply_symm_apply, op_id, CategoryTheory.Functor.map_id,
    Equiv.apply_symm_apply]
  exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)

theorem transport {X X' Y Y' : SSet.{u}} {p : X ⟶ Y} {p' : X' ⟶ Y'}
    (u : X ≅ X') (v : Y ≅ Y') (h : u.hom ≫ p' = p ≫ v.hom) (e : Δ[1] ⟶ X) :
    IsCartesianEdge p e ↔ IsCartesianEdge p' (e ≫ u.hom) := by
  have hh : u.inv ≫ p = p' ≫ v.inv := by
    rw [← cancel_mono v.hom, Category.assoc, ← h, Iso.inv_hom_id_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  constructor
  · intro he
    apply isCartesianEdge_of_isPullback
      (IsPullback.of_horiz_isIso (show CommSq u.inv p' p v.inv from ⟨hh⟩))
    simpa using he
  · exact isCartesianEdge_of_isPullback
      (IsPullback.of_horiz_isIso (show CommSq u.hom p p' v.hom from ⟨h⟩)) _

end Reversal

/-- The ordinary opcartesian universal property, including every subsequent base map. -/
def Universal (P : C ⥤ D) {X Y : C} (u : X ⟶ Y) : Prop :=
  ∀ (Z : C) (g : P.obj Y ⟶ P.obj Z) (w : X ⟶ Z), P.map u ≫ g = P.map w →
    ∃! v : Y ⟶ Z, P.map v = g ∧ u ≫ v = w

theorem cocartesian_iff (P : C ⥤ D) {X Y : C} (u : X ⟶ Y) :
    IsCocartesianEdge (nerveMap P) (edge u) ↔ Universal P u := by
  rw [IsCocartesianEdge, Reversal.transport _ _ (Reversal.square P), Reversal.edge_op]
  refine (isCartesianEdge_nerveMap_iff_isStronglyCartesian P.op u.op).trans ?_
  constructor
  · intro h Z g w e
    have hw : P.op.IsHomLift (g.op ≫ P.op.map u.op) w.op := by
      rw [show g.op ≫ P.op.map u.op = P.op.map w.op from congrArg Quiver.Hom.op e]
      exact Functor.IsHomLift.map _
    obtain ⟨v, ⟨hv,hv'⟩, hvu⟩ := Functor.IsStronglyCartesian.universal_property'
      (p := P.op) (f := P.op.map u.op) (φ := u.op) g.op w.op
    have e' := IsHomLift.eq_of_isHomLift P.op g.op v
    refine ⟨v.unop, ⟨congrArg Quiver.Hom.unop e'.symm, congrArg Quiver.Hom.unop hv'⟩, ?_⟩
    rintro v' ⟨rfl,rfl⟩
    exact congrArg Quiver.Hom.unop (hvu v'.op ⟨Functor.IsHomLift.map _, rfl⟩)
  · intro h
    refine ⟨fun {Z} g w hw => ?_⟩
    have he := IsHomLift.eq_of_isHomLift P.op (g ≫ P.op.map u.op) w
    obtain ⟨v, ⟨hv,hv'⟩, hvu⟩ := h Z.unop g.unop w.unop (congrArg Quiver.Hom.unop he)
    refine ⟨v.op, ⟨?_,congrArg Quiver.Hom.op hv'⟩, ?_⟩
    · rw [show g = P.op.map v.op from congrArg Quiver.Hom.op hv.symm]
      exact Functor.IsHomLift.map _
    · rintro v' ⟨hv'',hh⟩
      have hv1 := IsHomLift.eq_of_isHomLift P.op g v'
      exact congrArg Quiver.Hom.op (hvu v'.unop
        ⟨congrArg Quiver.Hom.unop hv1.symm, congrArg Quiver.Hom.unop hh⟩)

end
end RSTT.FinLifts
