import TriangulatedModel.ModalPairs

/-!
# Modal path induction after replacement

The diagonal of the modal display factors through the reflexivity
map of the replacement, pulled back to the image of the original
pair context. This first map is anodyne. Induction therefore produces
the comparison from identities of introduced terms to a modal identity.
Every comparison satisfying the computation rule is an equivalence.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


namespace Modal.Paths

open Universe.Split
open Identity

variable {F : Cubes.{u} ⥤ Cubes.{u}} [F.IsRightAdjoint]
    {E B : Cubes.{u}} (p : E ⟶ B) (Q : Replacement (Over.mk (F.map p)))


abbrev leftPath : Over (F.obj (pullback p p)) :=
  Over.mk (pullback.fst (endpoints p Q) (Identity.eval Q.q.hom))

abbrev toPath : (leftPath p Q).left ⟶ Identity.Path Q.q.hom :=
  pullback.snd _ _

theorem left_fibration : Fibration (leftPath p Q).hom := by
  have : Fibration (Identity.eval Q.q.hom) := Identity.fibration _ _ _ _
  exact (fibration_iff _).mpr ((fibrations _).of_isPullback
    (IsPullback.of_hasPullback _ _).flip (mem_fibrations _))

def atRefl : F.obj E ⟶ (leftPath p Q).left :=
  pullback.lift (F.map (Identity.diagonal p)) (Q.i.left ≫ Identity.refl Q.q.hom)
    (by rw [diagonal,Category.assoc,refl_over])

theorem firstPath : atRefl p Q ≫ (leftPath p Q).hom = F.map (Identity.diagonal p) :=
  pullback.lift_fst _ _ _

theorem secondPath : atRefl p Q ≫ toPath p Q = Q.i.left ≫ Identity.refl Q.q.hom :=
  pullback.lift_snd _ _ _

theorem atRefl_trivial (h : Stable F) [Fibration p] :
    trivialCofibrations _ (atRefl p Q) := by
  have hc : Fibration (Identity.eval Q.q.hom) := Identity.fibration _ _ _ _
  have : WeakEquivalence (toPath p Q) :=
    (isRightProper_iff _).mp proper (IsPullback.of_hasPullback _ _) hc (endpoints_weak p Q h)
  obtain ⟨c,w⟩ := (mem_trivialCofibrations_iff _).mp (Identity.refl_trivial Q.q.hom)
  have := (cof_iff _).mp c
  exact (mem_trivialCofibrations_iff _).mpr
    ⟨(cof_iff _).mpr (mono_of_mono_fac (secondPath p Q)),
      weakEquivalence_of_postcomp_of_fac (secondPath p Q)⟩

variable (R : Replacement (Over.mk (F.map (Identity.eval p))))

abbrev rightRefl := F.map (Identity.refl p) ≫ R.i.left

theorem comparison (h : Stable F) [Fibration p] :
    ∃ m : leftPath p Q ⟶ R.q, atRefl p Q ≫ m.left = rightRefl p R := by
  have : HasLiftingProperty (atRefl p Q) R.q.hom :=
    MorphismProperty.hasLiftingProperty_of_wfs _ _ (atRefl_trivial p Q h) (mem_fibrations _)
  let sq : CommSq (rightRefl p R) (atRefl p Q) R.q.hom (leftPath p Q).hom := by
    constructor
    rw [firstPath,rightRefl,Category.assoc,Over.w]
    change _ ≫ F.map (Identity.eval p) = _
    rw [← F.map_comp,refl_over]
  exact ⟨Over.homMk sq.lift sq.fac_right,sq.fac_left⟩

theorem weak (h : Stable F) [Fibration p]
    {m : leftPath p Q ⟶ R.q} (e : atRefl p Q ≫ m.left = rightRefl p R) :
    WeakEquivalence m.left := by
  have := ((mem_trivialCofibrations_iff _).mp (atRefl_trivial p Q h)).2
  have := ((mem_trivialCofibrations_iff _).mp (h.trivial _ (Identity.refl_trivial p))).2
  rw [← weakEquivalence_precomp_iff (atRefl p Q),e]
  unfold rightRefl
  infer_instance

theorem internal (h : Stable F) [Fibration p]
    {m : leftPath p Q ⟶ R.q} (e : atRefl p Q ≫ m.left = rightRefl p R)
    {T : Cubes.{u}} (x : T ⟶ F.obj (pullback p p)) :
    (∃ a : T ⟶ Fibers.isEquiv m, a ≫ Fibers.proof m = x) ∧
      trivialFibrations _ (pullback.fst x (Fibers.proof m)) := by
  have := left_fibration p Q
  have := weak p Q R h e
  have w := Fibers.total x m
  exact ⟨(Fibers.detects m x).mpr w,Fibers.unique m x w⟩

end Modal.Paths
end RSTT.Triangulated
