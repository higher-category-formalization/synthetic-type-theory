import NormalizedYoneda.Correction
import NaturalYoneda.BothVariables

/-! The evaluation family in the convention of right fibrations. -/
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

abbrev J := printedYonedaEmbedding A
abbrev W := small A ⨯ (P A).op
abbrev T := Family (J A)
abbrev R : W A ⟶ spaces.{u}.op :=
  CartesianMonoidalCategory.lift
    (prod.fst ≫ (opFunctorCompOpFunctorIso.app (small A)).inv)
    (prod.snd : W A ⟶ (P A).op) ≫ opFunctor.map (eval A)
abbrev D : Over (W A) := Over.mk (pullback.snd (opFunctor.map pointedSpacesProjection) (R A))
abbrev out := pullback.fst (opFunctor.map pointedSpacesProjection) (R A)

theorem D_right : rightFibrations (D A).hom :=
  rightFibrations.pullback_snd _ _
    ((leftFibrations_iff_op_rightFibrations _).1 leftFibrations_pointedSpacesProjection)

private theorem J_value :
    (small A).op ◁ J A ≫ eval A =
      Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u+1,u}) A.op A ≫ printedYonedaMap A := by
  rw [← uncurry_eq, J, printedYonedaEmbedding, uncurry_curry]

private theorem lifted_pair (X Y : SSet.{u}) (i : SimplexCategoryᵒᵖ)
    (a : X.obj i) (b : Y.obj i) :
    (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u+1,u} X Y).app i (ULift.up a, ULift.up b) =
      ULift.up (a,b) := by
  let L := SSet.uliftFunctor.{u+1,u}
  let z : (L.obj X ⊗ L.obj Y).obj i := (ULift.up a, ULift.up b)
  have hp := ConcreteCategory.congr_hom (NatTrans.congr_app
    (Functor.Monoidal.μ_fst L X Y) i) z
  have hq := ConcreteCategory.congr_hom (NatTrans.congr_app
    (Functor.Monoidal.μ_snd L X Y) i) z
  exact congrArg ULift.up (Prod.ext (congrArg ULift.down hp) (congrArg ULift.down hq))

theorem pair_value : pointMap (J A) ≫ R A =
    SSet.uliftFunctor.{u+1,u}.map (twistedArrowProjection A) ≫ rightYonedaLabel A := by
  rw [R,← Category.assoc,comp_lift,pointMap,prod.lift_fst_assoc,prod.lift_snd]
  apply SSet.hom_ext
  rintro ⟨n⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨b⟩
  apply opObjEquiv.injective
  let z : ((small A).op ⊗ small A).obj (op n) :=
    (ULift.up (opObjEquiv.symm ((twistedArrowSource A).app (op n) b)),
      ULift.up (opObjEquiv ((twistedArrowTarget A).app (op n) b)))
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (J_value A) (op n)) z
  refine h.trans ?_
  unfold z
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
  erw [lifted_pair A.op A]
  rw [← twistedArrowProjection_fst, ← twistedArrowProjection_snd]
  rfl

abbrev test (x : A _⦋0⦌) : (Δ[0] : SSet.{u+1}) ⟶ (Test (J A)).left :=
  SSet.const (Y := (SSet.uliftFunctor.{u+1,u}).obj (twistedArrow A))
    (ULift.up (SSet.Edge.id x).edge)

abbrev reverse {X : SSet.{u+1}} (f : (Δ[0] : SSet.{u+1}) ⟶ X) :=
  (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map f


end
end RSTT.NormalizedYoneda
