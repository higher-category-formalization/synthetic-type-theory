import HAComparison.Operads
import HigherAlgebra.Operad.FiberProducts
import LeanFormalizations.Quasicategories.CocartesianComposition

/-!
# Coherent Segal transport and the extra coCartesian condition

Both examples have the Segal equivalences for arbitrary transports along ρ.
Only the unrestricted example admits coCartesian lifts of all maps.
-/

open CategoryTheory HigherAlgebra HigherToposTheory
open HigherAlgebra.FinitePointed (ρ IsInert)
open HigherAlgebra.Quasicategory (nerveFiber IsFiberTransport)
open LeanFormalizations.Quasicategories (cocartesianFibrations_comp cocartesianFibrations_of_isIso)

namespace RSTT.HAComparison
open Simplicial.Transfer.FinStar FinLifts

noncomputable section
set_option backward.isDefEq.respectTransparency false

def restoreBase : FinitePointed.{0} ⥤ ClassifyingDiagram.Pointed.Size where
  obj N := ⟨N.arity⟩
  map f := decode f
  map_id N := by
    apply encode_injective
    rw [encode_decode]
    exact (changeBase.map_id ⟨N.arity⟩).symm
  map_comp {M N K} f g := by
    change decode (f ≫ g) = (decode f).seq (decode g)
    apply encode_injective
    rw [encode_decode, encode_seq, encode_decode, encode_decode]

/-- The base change is already a strict isomorphism at the nerve level. -/
def baseIso : nerve ClassifyingDiagram.Pointed.Size ≅ FinitePointed.nerve.{0} where
  hom := nerveMap changeBase
  inv := nerveMap restoreBase
  hom_inv_id := by
    have h : changeBase ⋙ restoreBase = 𝟭 _ := by
      refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
      intro X Y f
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact decode_encode f
    exact congrArg nerveMap h
  inv_hom_id := by
    have h : restoreBase ⋙ changeBase = 𝟭 _ := by
      refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
      intro X Y f
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact encode_decode f
    exact congrArg nerveMap h

variable (q : Prop) (A : Type) [AddCommGroup A]

/-- Reuse the lift and obstruction witnesses over the original skeleton. -/
theorem cocartesian_base :
    IsCocartesianFibration (projection q A) ↔ IsCocartesianFibration (p q A) := by
  rw [isCocartesianFibration_iff_shared, isCocartesianFibration_iff_shared]
  change LeanFormalizations.Quasicategories.cocartesianFibrations (p q A ≫ baseIso.hom) ↔ _
  constructor
  · intro h
    have v := cocartesianFibrations_comp _ _ h (cocartesianFibrations_of_isIso baseIso.inv)
    rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id] at v
  · exact fun h => cocartesianFibrations_comp _ _ h (cocartesianFibrations_of_isIso baseIso.hom)

theorem cocartesian_iff : IsCocartesianFibration (projection q A) ↔ q := by
  rw [cocartesian_base]
  by_cases h : q
  · rw [eq_true h]
    exact iff_true_intro (everywhere A)
  · rw [eq_false h]
    exact iff_false_intro (restricted A)

/-- A coherent transport along any inert map, including maps to arity zero. -/
theorem inert_transport {M N : FinitePointed.{0}} (f : M ⟶ N) (hf : IsInert f) :
    ∃ F : nerveFiber (projection q A) M ⟶ nerveFiber (projection q A) N,
      IsFiberTransport (projection q A) f F :=
  (isOperad q A).1.exists_isFiberTransport f hf

/-- All choices of coherent projections induce equivalences of quasicategories. -/
theorem all_transports (N : FinitePointed.{0})
    (F : ULift.{0} (Fin N.arity) →
      (nerveFiber (projection q A) N ⟶ nerveFiber (projection q A) (ar 1)))
    (h : ∀ i, IsFiberTransport (projection q A) (ρ N i) (F i)) :
    SSet.categoricalEquivalences (Limits.Pi.lift F) := by
  obtain ⟨h₁, h₂, h₃⟩ := isOperad q A
  exact (Operad.hasSegalObjects_iff_forall_categoricalEquivalences h₁ h₂).mp h₃ N F h

theorem fiber_power (N : FinitePointed.{0}) :
    ∃ F : ULift.{0} (Fin N.arity) →
      (nerveFiber (projection q A) N ⟶ nerveFiber (projection q A) (ar 1)),
      (∀ i, IsFiberTransport (projection q A) (ρ N i) (F i)) ∧
      SSet.categoricalEquivalences (Limits.Pi.lift F) := by
  choose F hF using fun i => inert_transport q A (ρ N i) (FinitePointed.isInert_ρ N i)
  exact ⟨F, hF, all_transports q A N F hF⟩

end
end RSTT.HAComparison
