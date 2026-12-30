import NormalizedYoneda.Orientation
import NormalizedYoneda.Cone
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-! Return the normalized comparison to the covariant orientation. -/
open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories HigherToposTheory
open scoped Simplicial
namespace RSTT.NormalizedYoneda
open TwistedTransfer TwistedTransfer.Laws RSTT.Simplicial Corepresentation
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
open SSet HigherToposTheory.WeakExponentialLimit RSTT.Simplicial.SpaceBridge
open NaturalYoneda (P small up eval)
variable (A : SSet.{u})


theorem chosen [A.Quasicategory] :
    ∃ (m : T A ⟶ D A) (d : Test (J A) ⟶ D A),
      Vertical (universal (J A) ≫ m) d ∧
      ∀ x : A _⦋0⦌, test A x ≫ d.left ≫ out A = reverse (unitPoint x) := by
  let : (P A).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (small A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  obtain ⟨m,hm⟩ := uncorrected A
  obtain ⟨s,hs,hs₀⟩ := Cone.universalCone A
  have hw : s ≫ opFunctor.map pointedSpacesProjection = (Test (J A)).hom ≫ R A :=
    hs.trans (pair_value A).symm
  let d : Test (J A) ⟶ D A := Over.homMk (pullback.lift s _ hw) (pullback.lift_snd _ _ _)
  obtain ⟨m',h⟩ := extend (J A) (D_right A) m hm d
  refine ⟨m',d,h,fun x => ?_⟩
  rw [show d.left ≫ out A = s from pullback.lift_fst _ _ _]
  simpa only [test,reverse,unitPoint,GrothPoint.identityPoint,Category.assoc] using hs₀ x

private def flip {K L : SSet.{u}} (f : K ⊗ Δ[1] ⟶ L) : K.op ⊗ Δ[1] ⟶ L.op :=
  (β_ K.op (Δ[1] : SSet.{u})).hom ≫ (cylinderReverse K).hom ≫
    SSet.opFunctor.map ((β_ K (Δ[1] : SSet.{u})).inv ≫ f)

theorem oppositeVertical {B : SSet.{u}} {X Y : Over B} {f g : X ⟶ Y} (h : Vertical f g) :
    Vertical ((overOpFunctor B).map g) ((overOpFunctor B).map f) := by
  obtain ⟨H,t,l,r⟩ := h
  refine ⟨flip H,?_,?_,?_⟩
  · change flip H ≫ opFunctor.map Y.hom = _
    rw [flip,Category.assoc,Category.assoc,← opFunctor.map_comp,Category.assoc,t]
    rfl
  · erw [flip,← Category.assoc,ι₀_braiding_eq_leftCylinderEndpoint,
      ← Category.assoc,cylinderReverse_hom_endpoint,← opFunctor.map_comp]
    change opFunctor.map (leftCylinderEndpoint 1 X.left ≫ _) = _
    rw [← ι₁_braiding_eq_leftCylinderEndpoint,Category.assoc,Iso.hom_inv_id_assoc,r]
    rfl
  · erw [flip,← Category.assoc,ι₁_braiding_eq_leftCylinderEndpoint,
      ← Category.assoc,cylinderReverse_hom_endpoint,← opFunctor.map_comp]
    change opFunctor.map (leftCylinderEndpoint 0 X.left ≫ _) = _
    rw [← ι₀_braiding_eq_leftCylinderEndpoint,Category.assoc,Iso.hom_inv_id_assoc,l]
    rfl

abbrev left := (overOpFunctor (W A)).obj (T A)
abbrev readD := opFunctor.map (out A) ≫
  (opFunctorCompOpFunctorIso.app (simplicialUndercategory onePointSpaceVertex.{u})).hom
abbrev readT (m : T A ⟶ D A) := opFunctor.map m.left ≫ readD A
abbrev row (x : A _⦋0⦌) : P A ⟶ (W A).op := (opFunctorCompOpFunctorIso.app (P A)).inv ≫
  opFunctor.map (prod.lift (SSet.const (Y := small A) (ULift.up x)) (𝟙 (P A).op))
abbrev identity (x : A _⦋0⦌) : (Δ[0] : SSet.{u+1}) ⟶ (left A).left :=
  reverse (test A x ≫ (universal (J A)).left)

theorem left_fibration [A.Quasicategory] : leftFibrations (left A).hom := by
  let : (P A).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact (rightFibrations_iff_op_leftFibrations _).1 (family_right (J A))

theorem readD_over : readD A ≫ pointedSpacesProjection =
    opFunctor.map (D A).hom ≫ split A ≫ eval A := by
  exact (display A).w

theorem readT_over (m : T A ⟶ D A) : readT A m ≫ pointedSpacesProjection =
    (left A).hom ≫ split A ≫ eval A := by
  rw [readT,Category.assoc,readD_over,← Category.assoc,← opFunctor.map_comp,m.w]
  rfl

theorem row_value (x : A _⦋0⦌) : row A x ≫ split A ≫ eval A = evaluation x := by
  rw [← Category.assoc]
  have h : row A x ≫ split A =
      CartesianMonoidalCategory.lift (SSet.const (printedYonedaEvaluationVertex x)) (𝟙 (P A)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,split,lift_fst,row,Category.assoc,← opFunctor.map_comp,prod.lift_fst,
        op_const,SSet.comp_const]
      rfl
    · erw [Category.assoc,split,lift_snd,row,Category.assoc,← Category.assoc (opFunctor.map _) (opFunctor.map _),
        ← opFunctor.map_comp,prod.lift_snd,opFunctor.map_id,Category.id_comp,Iso.inv_hom_id]
  rw [h]
  rfl

variable {A} (x : A _⦋0⦌)

theorem index : test A x ≫ pointMap (J A) =
    prod.lift (SSet.const (Y := small A) (ULift.up x))
      (SSet.const (Y := (P A).op) (opObjEquiv.symm (fixed x))) := by
  apply prod.hom_ext
  · rw [Category.assoc,pointMap,prod.lift_fst,prod.lift_fst,test,SSet.const_comp]
    congr 1
    apply congrArg ULift.up
    change A.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌).op _ = _
    rw [show AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ 1 by decide]
    exact (SSet.Edge.id x).src_eq
  · rw [Category.assoc,pointMap,prod.lift_snd,prod.lift_snd,test,
        ← Category.assoc,SSet.const_comp,SSet.const_comp,Corepresentation.fixed,← printedYonedaPresheaf_asVertex]
    congr 1
    have hx : (twistedArrowTarget (small A)).app (op ⦋0⦌)
        (ULift.up (SSet.Edge.id x).edge) =
        (opObjEquiv (X := small A) (n := op ⦋0⦌)).symm (ULift.up x) := by
      apply opObjEquiv.injective
      apply congrArg ULift.up
      change A.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌).op _ = _
      rw [show AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ 0 by decide]
      exact (SSet.Edge.id x).tgt_eq
    erw [hx]
    rfl

theorem index_op :
    reverse (test A x ≫ pointMap (J A)) =
      SSet.const (fixed x) ≫ row A x := by
  erw [index,row,reverse,← Category.assoc _ (opFunctorCompOpFunctorIso.app (P A)).inv]
  have h : (SSet.const (fixed x) : Δ[0] ⟶ _) ≫
      (opFunctorCompOpFunctorIso.app (P A)).inv =
      (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map
        (SSet.const (Y := (P A).op) (opObjEquiv.symm (fixed x)) : Δ[0] ⟶ _) := by
    rw [SSet.const_comp,op_const,SSet.comp_const]
    rfl
  rw [h,Category.assoc,← opFunctor.map_comp,prod.comp_lift,SSet.comp_const,Category.comp_id]

theorem identity_over : identity A x ≫ (left A).hom = SSet.const (fixed x) ≫ row A x := by
  rw [identity,← index_op]
  change reverse _ ≫ opFunctor.map (T A).hom = _
  rw [reverse,Category.assoc,← opFunctor.map_comp,Category.assoc,(universal (J A)).w]
  rfl

theorem read_point (d : Test (J A) ⟶ D A)
    (h : test A x ≫ d.left ≫ out A = reverse (unitPoint x)) :
    reverse (test A x) ≫ opFunctor.map d.left ≫ readD A = unitPoint x := by
  rw [reverse,readD,Category.assoc,← opFunctor.map_comp_assoc,← opFunctor.map_comp_assoc,Category.assoc,h]
  unfold reverse
  rw [opFunctor.map_comp,Category.assoc]
  apply SSet.yonedaEquiv.injective
  generalize unitPoint x = y
  obtain ⟨v,rfl⟩ := SSet.yonedaEquiv.symm.surjective y
  rw [SSet.yonedaEquiv_symm_zero,op_const,op_const,SSet.const_comp,SSet.comp_const,SSet.comp_const]
  rfl

theorem normalizedWith (u : Test (J A) ⟶ T A) {m : T A ⟶ D A} {d : Test (J A) ⟶ D A}
    (h : Vertical (u ≫ m) d)
    (hd : test A x ≫ d.left ≫ out A = reverse (unitPoint x)) :
    Normalized x (reverse (test A x ≫ u.left) ≫ readT A m) := by
  have z := oppositeVertical h
  have h₁ := TwistedTransfer.Laws.change (reverse (test A x)) z
  have h₂ := push (readD_over A) h₁
  change Motion _ _ (reverse (test A x) ≫ opFunctor.map d.left ≫ readD A)
    (reverse (test A x) ≫ opFunctor.map (u.left ≫ m.left) ≫ readD A) at h₂
  rw [read_point x d hd,opFunctor.map_comp,Category.assoc] at h₂
  have w : reverse (test A x ≫ u.left) = reverse (test A x) ≫ opFunctor.map u.left := by
    rw [reverse,reverse,opFunctor.map_comp,Category.assoc]
  rw [w,readT,Category.assoc]
  unfold base at h₂
  erw [Category.assoc,Category.assoc,whiskerRight_fst_assoc] at h₂
  have l := (motion_endpoints h₂).1
  erw [ι₀_fst_assoc] at l
  rw [l] at h₂
  exact h₂


end
end RSTT.NormalizedYoneda
