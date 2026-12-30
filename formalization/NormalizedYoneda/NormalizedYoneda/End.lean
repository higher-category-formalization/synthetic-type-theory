import NormalizedYoneda.Right
import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonEquivalence

/-!
# Extending along the twisted arrow diagram

Pull back a section along an inverse to the unnormalized comparison. The
mapping-space end formula reads this section as one edge of diagrams.
Right transport changes the source of all arrows simultaneously.
-/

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

open SSet HigherToposTheory.WeakExponentialLimit
variable {K C : SSet.{u}} (J : K ⟶ C)

abbrev Base := K ⨯ C.op
abbrev pair := prod.lift (prod.fst ≫ J) (prod.snd : K ⨯ C.op ⟶ C.op)
abbrev Family : Over (K ⨯ C.op) := Over.mk (pullback.snd (twistedArrowProjection C) (pair J))
abbrev pointMap := prod.lift (twistedArrowSource K) (twistedArrowTarget K ≫ opFunctor.map J)
abbrev Test : Over (K ⨯ C.op) := Over.mk (pointMap J)
abbrev forget := pullback.fst (twistedArrowProjection C) (pair J)

theorem point_pair : pointMap J ≫ pair J =
    prod.lift (twistedArrowSource K ≫ J) (twistedArrowTarget K ≫ opFunctor.map J) := by
  apply prod.hom_ext <;> simp [pair, pointMap]

theorem ends (s : Test J ⟶ Family J) :
    (s.left ≫ forget J) ≫ twistedArrowSource C = twistedArrowSource K ≫ J ∧
    (s.left ≫ forget J) ≫ twistedArrowTarget C = twistedArrowTarget K ≫ opFunctor.map J := by
  have h : (s.left ≫ forget J) ≫ twistedArrowProjection C =
      prod.lift (twistedArrowSource K ≫ J) (twistedArrowTarget K ≫ opFunctor.map J) := by
    rw [Category.assoc, forget, pullback.condition, ← Category.assoc,
      show s.left ≫ pullback.snd (twistedArrowProjection C) (pair J) = pointMap J from s.w, point_pair]
  constructor
  · rw [← twistedArrowProjection_fst, ← Category.assoc, h, prod.lift_fst]
  · rw [← twistedArrowProjection_snd, ← Category.assoc, h, prod.lift_snd]

abbrev group := ((ihom K).obj C).Edge (diagramVertex J) (diagramVertex J)

def along (e : group J) : twistedArrow K ⟶ twistedArrow C :=
  (originalEndSection (diagramEdgeRightTransformation e ≫ rightTransformationsToEnd J J)).left ≫
    pullback.fst _ _
theorem read [K.Quasicategory] [C.Quasicategory] (s : Test J ⟶ Family J) :
    ∃ e : group J, Motion (twistedArrowProjection C)
      (base (pointMap J ≫ pair J)) (s.left ≫ forget J) (along J e) := by
  let t := mappingEndPoint _ (ends J s).1 (ends J s).2
  obtain ⟨e,h⟩ := exists_classifiedEndSectionMatchesEdge (Z := J) (E := J) t
  obtain ⟨H,hH⟩ := originalEndSection_homotopicOfClassified h
  let p := pullback.fst (twistedArrowProjection C) (endBaseMap J J)
  refine ⟨e,H.h ≫ p,?_,?_,?_⟩
  · rw [Category.assoc, show p ≫ _ = _ from pullback.condition, ← Category.assoc]
    erw [hH]
    change (fst _ _ ≫ twistedArrowProjection K) ≫ endBaseMap J J = _
    rw [Category.assoc, twistedArrowProjection_endBaseMap, base, point_pair]
  · rw [← Category.assoc, H.h₀, originalEndSection_left, Category.assoc, endFamilyEquiv_fst]
    unfold t mappingEndPoint
    erw [Equiv.apply_symm_apply]
    erw [lift_fst_assoc, Category.id_comp]
  · rw [← Category.assoc, H.h₁]
    rfl


end
end RSTT.NormalizedYoneda
