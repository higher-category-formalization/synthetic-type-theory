import SpaceBridge.Nerve
import SpaceBridge.Size
import ReedyYoneda.Native

/-! Classifying the HCFP family with its strict pullback, including all simplices. -/
open CategoryTheory Limits Opposite SSet MorphismProperty
open LeanFormalizations.Quasicategories LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial
open HigherToposTheory

namespace RSTT.Simplicial.SpaceBridge
open Transfer Transfer.Reedy DirectedUniverse
universe u v
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

open Families.Universe Split.External.Native
open Transfer.Double

variable {X Y : Double.{u+1}} {p : Hom X Y}

theorem pull {U V : Double.{u+1}} {q : Hom U V} (C : Classification p q) :
    IsPullback (map C.tag) (map p) (map q) (map C.name) := by
  refine IsPullback.of_forall_isPullback_app fun m =>
    IsPullback.of_forall_isPullback_app fun n => (Types.isPullback_iff _ _ _ _).mpr ?_
  refine ⟨?_, fun a b h => C.ext _ _ h.2 h.1, fun z y h => ?_⟩
  · apply ConcreteCategory.hom_ext
    intro x
    exact Hom.at C.comm x
  · exact ⟨C.solve y z h,C.tagged y z h,C.over y z h⟩

def presentSmall (s : ∀ {m n} (y : Y.level m n), Small.{u} {x // p.app x = y}) :
    Presentation.{u} p where
  Slot y := let := s y; Shrink.{u} {x // p.app x = y}
  read y z := let := s y; ((equivShrink.{u} {x // p.app x = y}).symm z).val
  over y z := by let := s y; exact ((equivShrink.{u} {x // p.app x = y}).symm z).property
  write y x h := let := s y; equivShrink.{u} {x // p.app x = y} ⟨x,h⟩
  read_write y x h := by
    let := s y
    exact congrArg Subtype.val ((equivShrink.{u} {x // p.app x = y}).symm_apply_apply ⟨x,h⟩)
  inj y := by
    let := s y
    exact fun _ _ e => (equivShrink.{u} {x // p.app x = y}).symm.injective (Subtype.ext e)

theorem classify {E B : BisimplicialSet.{u+1}} {q : E ⟶ B} (hq : IsReedyLeftFibration q)
    (s : ∀ {m n : ℕ} (y : (B.obj (op ⦋m⦌)).obj (op ⦋n⦌)),
      Small.{u} {x // (q.app (op ⦋m⦌)).app (op ⦋n⦌) x = y}) :
    ∃ (a : B ⟶ obj Spaces.{u}), ∃ t, IsPullback t q (map pointed) a := by
  obtain ⟨Y,rfl⟩ : ∃ Y : Double.{u+1}, obj Y = B := ⟨_,presented B⟩
  obtain ⟨X,rfl⟩ : ∃ X : Double.{u+1}, obj X = E := ⟨_,presented E⟩
  obtain ⟨f,rfl⟩ : ∃ f : Hom X Y, map f = q := ⟨_,read_map q⟩
  let c := tests.classify (presentSmall (p := f) s) ((test_iff f).mpr hq)
  exact ⟨_,_,pull c⟩

theorem encode_exists : ∃ (a : spaces.{u} ⟶ codes.{u}), ∃ t,
    IsPullback t pointedSpacesProjection family a := by
  obtain ⟨a,t,h⟩ := classify (Nerve.coherent_left leftFibrations_pointedSpacesProjection.{u})
    smallNerve
  let e := coherentNerveCompRowZeroIso
  let _ : PreservesLimits rowZero.{u+1} := verticallyDiscreteAdjRowZero.{u+1}.rightAdjoint_preservesLimits
  refine ⟨(e.app spaces.{u}).inv ≫ rowZero.map a, (e.app (simplicialUndercategory onePointSpaceVertex.{u})).inv ≫ rowZero.map t, ?_⟩
  exact (h.map rowZero).of_iso (e.app _) (Iso.refl _) (e.app _) (Iso.refl _)
    (by rw [Iso.refl_hom,Category.comp_id,Iso.hom_inv_id_assoc])
    (e.hom.naturality pointedSpacesProjection) (by simp)
    (by rw [Iso.refl_hom,Category.comp_id,Iso.hom_inv_id_assoc])

/-- Name a space by classifying the coherent nerve of the pointed projection. -/
def encodeSpaces := Classical.choose encode_exists.{u}
def encodePoints := Classical.choose (Classical.choose_spec encode_exists.{u})

theorem encode_pullback :
    IsPullback encodePoints.{u} pointedSpacesProjection family encodeSpaces :=
  Classical.choose_spec (Classical.choose_spec encode_exists)

end
end RSTT.Simplicial.SpaceBridge
