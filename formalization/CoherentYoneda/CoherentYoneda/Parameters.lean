import SpaceBridge.Faithful
import CoherentYoneda.Pair.Restriction

/-! One transformation, with both horizontal and vertical parameters. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial

namespace RSTT.YonedaBridge
open Simplicial.SpaceBridge
open Simplicial.Split Simplicial.Split.Representable
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000
set_option maxRecDepth 5200
open CartesianMonoidalCategory
open VerticalSlice ReedySliceRestriction

namespace Pair
variable {X Z : BisimplicialSet.{u}} (a b : Vertex X)

/-- A transformation with a bisimplicial parameter. Both restrictions
use this map, so their comparison is independent of Yoneda evaluation. -/
structure Family (Z : BisimplicialSet.{u}) where
  act : R a ⊗ Z ⟶ R b
  over : act ≫ rep b = fst _ _ ≫ rep a

namespace Family
variable (F : Family a b Z)

def vertical : Axes.objects Z ⟶ maps a b :=
  (verticalSliceMappingSpaceHomEquiv (rep b) (rep a) _).symm
    ⟨(_ ◁ Axes.augment Z) ≫ F.act, by rw [Category.assoc,F.over,whiskerLeft_fst_assoc]⟩

def horizontal : Q Z ⟶ sections a b :=
  (sectionSpaceHomEquiv (under b) (under a) _).symm
    ⟨((rowIso a).inv ▷ Q Z) ≫ rowZero.map F.act ≫ (rowIso b).hom, by
      rw [Category.assoc,Category.assoc,row_proj,← Functor.map_comp,F.over,Functor.map_comp]
      change _ ≫ fst _ _ ≫ rowZero.map (rep a) = _
      rw [whiskerRight_fst_assoc,← row_proj,Iso.inv_hom_id_assoc]⟩

def atUnit : Z ⟶ M a b :=
  pullback.lift (lift (vertexObjectIsTerminal.from Z ≫ covariantRepresentableIdentityMap X a)
    (𝟙 Z) ≫ F.act) (vertexObjectIsTerminal.from Z)
    (by rw [Category.assoc,F.over,lift_fst_assoc,Category.assoc])


theorem vertical_eval :
    F.vertical ≫ covariantYonedaEvaluation (rep b) a =
      F.atUnit.app (op ⦋0⦌) ≫ (verticalFiber a b).hom := by
  apply pullback.hom_ext _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc,Category.assoc,Representable.read]
  have he : (verticalFiber a b).hom ≫ Representable.proj a (rep b) =
      (pullback.fst (rep b) (pt a)).app (op ⦋0⦌) := by
    simp only [verticalFiber,Representable.proj,Iso.trans_hom,asIso_hom,Category.assoc,pullback.map,
      pullback.lift_fst,Category.comp_id,IsPullback.isoPullback_hom_fst]
    rfl
  rw [he,← NatTrans.comp_app,atUnit,pullback.lift_fst]
  unfold ReedySliceRestriction.family vertical
  rw [Equiv.apply_symm_apply]
  dsimp only
  rw [constantPair]
  let d (T : BisimplicialSet.{u}) := CartesianMonoidalCategory.lift
    (vertexObjectIsTerminal.from T ≫ covariantRepresentableIdentityMap X a) (𝟙 T)
  have e : d (verticalParameter (Axes.objects Z)) ≫ R a ◁ Axes.augment Z =
      Axes.augment Z ≫ d Z := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [d,Category.assoc,whiskerLeft_fst,lift_fst]
      rw [← Category.assoc,vertexObjectIsTerminal.hom_ext
        (Axes.augment Z ≫ vertexObjectIsTerminal.from Z) _]
    · simp only [d,Category.assoc,whiskerLeft_snd,lift_snd_assoc,lift_snd,Category.id_comp,Category.comp_id]
  rw [← Category.assoc,e,Category.assoc,in_base]
  have w : verticalParameterHomEquiv _ _ (Axes.augment Z) = 𝟙 _ := by
    have d0 : Axes.drop (op ⦋0⦌) = 𝟙 _ :=
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
    change Z.map (Axes.drop (op ⦋0⦌)) = _
    rw [d0,CategoryTheory.Functor.map_id]
  rw [w,Category.id_comp]

theorem horizontal_eval :
    F.horizontal ≫ rowEval a b = rowZero.map F.atUnit ≫ (leftFiber a b).hom := by
  apply pullback.hom_ext _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  let p := pullback.fst (under b) (SSet.const (source a) : (Δ[0] : SSet.{u}) ⟶ Q X)
  have he : (leftFiber a b).hom ≫ p =
      rowZero.map (pullback.fst (rep b) (pt a)) ≫ (rowIso b).hom := by
    simp only [leftFiber,p,under,Iso.trans_hom,asIso_hom,Category.assoc,pullback.map,pullback.lift_fst,
      IsPullback.isoPullback_hom_fst_assoc]
  change (_ ≫ pointUndercategorySectionEvaluation (under b) (source a)) ≫ p = _ ≫ p
  rw [Category.assoc,Category.assoc,he,← Functor.map_comp_assoc,atUnit,pullback.lift_fst,
    Functor.map_comp]
  unfold p
  rw [pointUndercategorySectionEvaluation_fst_eq_family,horizontal,Equiv.apply_symm_apply]
  dsimp only
  have idrow : rowZero.map (covariantRepresentableIdentityMap X a) ≫ (rowIso a).hom =
      (SSet.const (pointUndercategoryIdentity (source a)) : (Δ[0] : SSet.{u}) ⟶ _) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,point_row,covariantRepresentableIdentityMap,
      Equiv.apply_symm_apply,row_unit,SSet.yonedaEquiv_const]

  let q := rowZero.map (covariantRepresentableIdentityMap X a)
  let l : Q Z ⟶ rowZero.obj vertexObject := SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) (X := Q Z)
  have k : SSet.const (pointUndercategoryIdentity (source a)) ▷ Q Z ≫ ((rowIso a).inv ▷ Q Z) =
      q ▷ Q Z := by
    rw [← idrow,← comp_whiskerRight,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  rw [← Category.assoc _ ((rowIso a).inv ▷ Q Z),k]
  have L : l = rowZero.map (vertexObjectIsTerminal.from Z) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have t : lift l (𝟙 (Q Z)) ≫ q ▷ Q Z =
      lift (rowZero.map (vertexObjectIsTerminal.from Z) ≫ q) (𝟙 (Q Z)) := by
    rw [L]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,whiskerRight_fst,lift_fst_assoc,lift_fst]
    · rw [Category.assoc,whiskerRight_snd,lift_snd,lift_snd]
  rw [← Category.assoc,t]
  exact (Category.assoc _ _ _).symm

open HigherToposTheory.WeakExponentialLimit.Dugger

theorem vertical_leg :
    F.vertical ≫ cssLeg a b = F.atUnit.app (op ⦋0⦌) ≫ Axes.vertical (M a b) := by
  unfold cssLeg Representable.evaluation fromOrdered ordered
  rw [← Category.assoc F.vertical,← Category.assoc F.vertical,F.vertical_eval]
  simp

theorem horizontal_leg :
    F.horizontal ≫ rowLeg a b = rowZero.map F.atUnit ≫ Axes.horizontal (M a b) := by
  rw [rowLeg,← Category.assoc,F.horizontal_eval,fromLeft,Category.assoc,Iso.hom_inv_id_assoc]

theorem parametric :
    F.vertical ≫ cssLeg a b = Axes.vertical Z ≫ bisimplicialDiagonal.map F.atUnit ∧
    F.horizontal ≫ rowLeg a b = Axes.horizontal Z ≫ bisimplicialDiagonal.map F.atUnit := by
  rw [F.vertical_leg,F.horizontal_leg,Axes.vertical_natural,Axes.horizontal_natural]
  exact ⟨rfl,rfl⟩

end Family
end Pair

end
end RSTT.YonedaBridge
