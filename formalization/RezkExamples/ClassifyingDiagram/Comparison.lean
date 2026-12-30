import ClassifyingDiagram.Elements
import LeanFormalizations.CompleteSegalSpaces.ReedyExternalProductLifting

/-!
# A bisimplicial isomorphism over the classifying diagram

Transport the Reedy left fibration test along an isomorphism of arrows,
then apply it to the functor forgetting an element. Both the source and
the target of that functor carry complete Segal space structures.
-/
namespace RSTT.ClassifyingDiagram
open CategoryTheory Opposite LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial MonoidalCategory
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000
set_option maxRecDepth 4096
open MorphismProperty

theorem left_of_iso {E X E' X' : BisimplicialSet.{u}} {p : E ⟶ X} {q : E' ⟶ X'}
    (e : Arrow.mk p ≅ Arrow.mk q) (hp : IsReedyLeftFibration p) :
    IsReedyLeftFibration q := by
  constructor
  · rw [isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp]
    exact (reedyGeneratingTrivialCofibrations.rlp.arrow_mk_iso_iff e).mp
      ((isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp _).mp hp.1)
  · intro n A B j hj
    apply (relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct _ _ q).mpr
    apply (HasLiftingProperty.iff_of_arrow_iso_right _ e).mp
    exact (relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct _ _ p).mp
      (hp.2 n j hj)

namespace Names
variable {C : Type u} [SmallCategory C] {a : C} {F : SetFamily C} (R : Names a F)

def level (m : ℕ) : (total a).obj (op ⦋m⦌) ≅ (diagram (Elements F)).obj (op ⦋m⦌) :=
  NatIso.ofComponents (fun n => (R.compareCells m n.unop.len).toIso) fun {n k} η => by
    apply ConcreteCategory.hom_ext
    intro s
    have p := R.compare_change (m := m) (n := n.unop.len) s (𝟙 ⦋m⦌) η.unop
    unfold change at p
    rw [op_id, (total a).map_id, (diagram (Elements F)).map_id] at p
    exact p

def comparison : total a ≅ diagram (Elements F) :=
  NatIso.ofComponents (fun m => R.level m.unop.len) fun {m j} θ => by
    ext n s
    have p := R.compare_change (m := m.unop.len) (n := n.unop.len) s θ.unop (𝟙 n.unop)
    unfold change at p
    rw [op_id, ((total a).obj _).map_id, ((diagram (Elements F)).obj _).map_id] at p
    exact p

theorem over_base : R.comparison.hom ≫ onFunctor (drop F) = projection a := by
  ext m n s
  exact R.compare_drop (m := m.unop.len) (n := n.unop.len) s

def arrow : Arrow.mk (projection a) ≅ Arrow.mk (onFunctor (drop F)) :=
  Arrow.isoMk R.comparison (Iso.refl _) (by
    change R.comparison.hom ≫ onFunctor (drop F) = projection a ≫ 𝟙 _
    rw [R.over_base,Category.comp_id])

include R in
theorem left : IsReedyLeftFibration (onFunctor (drop F)) :=
  left_of_iso R.arrow (leftFibration a)

end Names

end
end RSTT.ClassifyingDiagram
