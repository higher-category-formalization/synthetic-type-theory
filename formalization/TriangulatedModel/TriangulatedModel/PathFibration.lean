import TriangulatedModel.Extension

/-!
# Relative path fibrations

The endpoint map for a vertical path is the Leibniz cotensor at
the boundary of the one-simplex. The proof works for any relative
boundary. It uses the injective model, not just pointwise fibrancy.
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

open MonoidalCategory MonoidalClosed

variable {U V E B X : Cubes.{u}} {K L : SSet.{u}}

def row {i : U ⟶ V} {j : E ⟶ B}
    (P : (curriedTensor Cubes.{u}).PushoutObjObj i j) (d : Shapeᵒᵖ) :
    (curriedTensor SSet.{u}).PushoutObjObj (i.app d) (j.app d) :=
  let H := (evaluation Shapeᵒᵖ SSet.{u}).obj d
  { pt := H.obj P.pt
    inl := H.map P.inl
    inr := H.map P.inr
    isPushout := H.map_isPushout P.isPushout
    ι := H.map P.ι
    inl_ι := (H.map_comp _ _).symm.trans (congrArg H.map P.inl_ι)
    inr_ι := (H.map_comp _ _).symm.trans (congrArg H.map P.inr_ι) }

theorem pushout_trivial {i : U ⟶ V} {j : E ⟶ B}
    (hi : Mono i) (hj : Mono j) (w : WeakEquivalence i ∨ WeakEquivalence j)
    (P : (curriedTensor Cubes.{u}).PushoutObjObj i j) : trivialCofibrations _ P.ι := by
  have h (d : Shapeᵒᵖ) : trivialCofibrations _ (P.ι.app d) :=
    (kanQuillen_cartesian_pushoutProduct (row P d)
      ((SSet.modelCategoryQuillen.cofibration_iff _).mpr ((NatTrans.mono_iff_mono_app _).mp hi d))
      ((SSet.modelCategoryQuillen.cofibration_iff _).mpr ((NatTrans.mono_iff_mono_app _).mp hj d))).2
      (w.imp (fun h => (weak_iff _).mp h d) (fun h => (weak_iff _).mp h d))
  change cofibrations _ _ ∧ weakEquivalences _ _
  rw [(classes _).cof, (classes _).weak]
  exact ⟨fun d => (h d).1, fun d => (h d).2⟩

variable {i : K ⟶ L} {p : E ⟶ B} (P : Problem i p)

theorem problem_fibration [Mono i] [Fibration p] : Fibration P.π := by
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro X Y j hj
  have hi : Mono (constant.map i) := (NatTrans.mono_iff_mono_app _).mpr fun _ => inferInstanceAs (Mono i)
  have hj' := (cof_iff j).mp ((cofibration_iff _).mpr hj.1)
  let Q := Functor.PushoutObjObj.ofHasPushout (curriedTensor Cubes.{u}) (constant.map i) j
  exact (ParametrizedAdjunction.hasLiftingProperty_iff internalHomAdjunction₂ Q P).mp
    (MorphismProperty.hasLiftingProperty_of_wfs _ _
      (pushout_trivial hi hj' (.inr ((weakEquivalence_iff _).mpr hj.2)) Q)
      (mem_fibrations p))

theorem display_fibration [Mono i] [Fibration p] (x : X ⟶ P.pt) :
    Fibration (display P x) := by
  have := problem_fibration P
  rw [fibration_iff]
  exact (fibrations _).of_isPullback (IsPullback.of_hasPullback P.π x) (mem_fibrations P.π)

theorem problem_trivial [Mono i] [WeakEquivalence i] [Fibration p] :
    trivialFibrations _ P.π := by
  rw [← cofibrations_rlp]
  intro X Y j hj
  have hi : Mono (constant.map i) := (NatTrans.mono_iff_mono_app _).mpr fun _ => inferInstanceAs (Mono i)
  have hj' := (cof_iff j).mp ((cofibration_iff _).mpr hj)
  let Q := Functor.PushoutObjObj.ofHasPushout (curriedTensor Cubes.{u}) (constant.map i) j
  exact (ParametrizedAdjunction.hasLiftingProperty_iff internalHomAdjunction₂ Q P).mp
    (MorphismProperty.hasLiftingProperty_of_wfs _ _
      (pushout_trivial hi hj' (.inl (constant_weak i)) Q) (mem_fibrations p))

/-- The actual vertical path with both endpoints and base path prescribed. -/
abbrev pathProblem (p : E ⟶ B) := problem (SSet.boundary.{u} 1).ι p

theorem path_fibration [Fibration p] (x : X ⟶ (pathProblem p).pt) :
    Fibration (display (pathProblem p) x) := display_fibration _ _

end RSTT.Triangulated
