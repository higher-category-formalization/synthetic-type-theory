import TriangulatedModel.TruncationDetection
import TriangulatedModel.TruncationUnit

/-! # Detection by the decoded unit and idempotence -/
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


namespace Truncation
open Universe

open HomotopyPushout HomotopyPushout.Section Universe.Split
namespace Universal
open Context
variable {Γ Δ : Cubes.{u+1}}

variable (a : (universeType Γ).Value)

def induced : (decode a).total ⟶ (decode (trunc a)).total :=
  (decode (trunc a)).pair (decode a).projection ((decode a).body _ (Universal.unit a))

theorem induced_eq : induced a = (inclusion a).left ≫ (present a).toTotal.hom := by
  apply (decode (trunc a)).square.hom_ext
  · rw [induced,Family.pair_coord,compute,Category.assoc,Presents.value]
  · rw [induced,Family.pair_projection,Category.assoc,Presents.projection,Over.w]
    rfl

theorem detects :
    (∃ d : Γ ⟶ (mere Universe.generic).left, d ≫ (mere Universe.generic).hom = a.val) ↔
      WeakEquivalence (induced a) := by
  have : Fibration Universe.generic.{u} := Universe.fibration
  rw [induced_eq,weakEquivalence_postcomp_iff]
  exact Truncation.detects Universe.generic a.val

theorem mono : Mono (decode (trunc a)).projection := by
  have e : (decode (trunc a)).projection = (present a).toTotal.inv ≫ (image a).hom := by
    rw [← (present a).projection,Iso.inv_hom_id_assoc]
  rw [e]
  infer_instance

theorem idempotent : IsIso (induced (trunc a)) := by
  have : Mono (decode (trunc a)).projection := mono a
  have e : induced (trunc a) ≫ (decode (trunc (trunc a))).projection =
      (decode (trunc a)).projection := Family.pair_projection _ _ _
  have : Mono (induced (trunc a)) := mono_of_mono_fac e
  have : Epi (induced (trunc a)) := by rw [induced_eq];infer_instance
  rw [NatTrans.isIso_iff_isIso_app]
  intro j
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  apply (isIso_iff_bijective _).mpr
  exact ⟨(mono_iff_injective _).mp inferInstance,(epi_iff_surjective _).mp inferInstance⟩

theorem mere_after :
    trivialFibrations _ (pullback.fst (trunc a).val (mere Universe.generic).hom) := by
  have : IsIso (induced (trunc a)) := idempotent a
  have := (detects (trunc a)).mpr inferInstance
  have : Fibration Universe.generic.{u} := Universe.fibration
  have := (Truncation.detects Universe.generic (trunc a).val).mp ‹∃ d, _›
  exact mere_trivial _ _

end Universal
end Truncation
end RSTT.Triangulated
