import TriangulatedModel.SmallTest
import HigherToposTheory.Chapter4.GeometricUniverseLift
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# Raising an arbitrary injective fibration

Shrink both ends of a small test by uncurrying to presheaves of
types. The resulting square descends by full faithfulness. No
fibrancy condition is needed on the base.
-/
open CategoryTheory Limits Opposite
open TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section

namespace RSTT.Triangulated
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
attribute [local instance] kanQuillenModelCategory

namespace SmallTest
private theorem transport {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) (ff : F.FullyFaithful) {X Y A B : C} {i : A ⟶ B} {p : X ⟶ Y}
    (h : HasLiftingProperty i p) : HasLiftingProperty (F.map i) (F.map p) := by
  constructor
  intro a b sq
  have t : CommSq (ff.preimage a) i p (ff.preimage b) := by
    constructor
    apply ff.map_injective
    rw [Functor.map_comp,Functor.map_comp,ff.map_preimage,ff.map_preimage,sq.w]
  refine ⟨⟨{ l := F.map t.lift, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← Functor.map_comp,t.fac_left,ff.map_preimage]
  · rw [← Functor.map_comp,t.fac_right,ff.map_preimage]

abbrev raise : Cubes.{u} ⥤ Cubes.{max u v} :=
  (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v,u}

theorem small_iso (A : Cubes.{max u v}) (hA : ∀ j d, Small.{u} ((A.obj j).obj d)) :
    ∃ T, Nonempty (raise.{u,v}.obj T ≅ A) := by
  let P := uncurryEquiv.functor.obj A
  have : FunctorToTypes.Small.{u} P := fun z => hA z.1 z.2
  let K := FunctorToTypes.shrink.{u} P
  let e : K ⋙ uliftFunctor.{v,u} ≅ P :=
    NatIso.ofComponents (fun d => (Equiv.ulift.trans (equivShrink (P.obj d)).symm).toIso)
      (by
        intro a b f
        ext x
        exact (Equiv.symm_apply_apply (equivShrink (P.obj b)) _))
  exact ⟨uncurryEquiv.inverse.obj K,
    ⟨uncurryEquiv.inverse.mapIso e ≪≫ (uncurryEquiv.unitIso.app A).symm⟩⟩

theorem reflect_trivial {A B : Cubes.{u}} (i : A ⟶ B)
    (h : trivialCofibrations Cubes (raise.{u,v}.map i)) :
    trivialCofibrations Cubes i := by
  have hm := (cof_iff _).mp ((cofibration_iff _).mpr h.1)
  have ff := fullyFaithfulSSetULift.{u,v}.whiskeringRight Shapeᵒᵖ
  have mono : Mono i := by
    constructor; intro Z a b e
    apply ff.map_injective
    apply (cancel_mono (raise.{u,v}.map i)).mp
    rw [← Functor.map_comp,← Functor.map_comp,e]
  refine ⟨(cofibration_iff _).mp ((cof_iff _).mpr mono),?_⟩
  have hw := h.2
  rw [(classes _).weak] at hw ⊢
  exact fun j => (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u,v} _).mp (hw j)

end SmallTest

open SmallTest in
theorem fibration_ulift {X Y : Cubes.{u}} (p : X ⟶ Y) [Fibration p] :
    Fibration (Functor.whiskerRight p SSet.uliftFunctor.{v,u}) := by
  change Fibration (raise.{u,v}.map p)
  apply fibration_of_small_tests.{max u v,u}
  intro A B i hA hB hi
  obtain ⟨A',⟨a⟩⟩ := small_iso.{u,v} A hA
  obtain ⟨B',⟨b⟩⟩ := small_iso.{u,v} B hB
  let ff := fullyFaithfulSSetULift.{u,v}.whiskeringRight Shapeᵒᵖ
  let j := ff.preimage (a.hom ≫ i ≫ b.inv)
  have eq : raise.{u,v}.map j = a.hom ≫ i ≫ b.inv := ff.map_preimage _
  let e : Arrow.mk (raise.{u,v}.map j) ≅ Arrow.mk i :=
    Arrow.isoMk a b (by rw [eq]; simp)
  have hj := reflect_trivial.{u,v} j ((MorphismProperty.arrow_mk_iso_iff
    (trivialCofibrations Cubes) e).mpr hi)
  exact (HasLiftingProperty.iff_of_arrow_iso_left e _).mp
    (SmallTest.transport _ ff (MorphismProperty.hasLiftingProperty_of_wfs _ _ hj (mem_fibrations p)))

end RSTT.Triangulated
