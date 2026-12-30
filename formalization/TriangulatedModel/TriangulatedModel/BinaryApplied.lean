import TriangulatedModel.BinaryOperation

/-! # Projections of the binary operation at two open codes -/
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


namespace HomotopyPushout
open Universe Universe.Split
variable {Γ Δ : Cubes.{u+1}}

namespace Binary
open Section

namespace Universal
open Context


abbrev tail := Rule.tail X.{u} Y Q
abbrev R' := Rule.rightType X.{u} Y Q
abbrev body := Rule.proofFamily X.{u} Y Q
abbrev tailTerm := Rule.pairTerm X.{u} Y Q

variable (a b : (universeType Γ).Value)

abbrev lhs := L.pull (name a b)
abbrev rest := tail.pull (L.lift (name a b))
abbrev appliedType := (lhs a b).sigma (rest a b)

def applied : (appliedType a b).Value :=
  ⟨(applyAt a b (𝟙 Γ) (sumElim Γ)).val,
    (applyAt a b (𝟙 Γ) (sumElim Γ)).2.trans (L.encode_pull tail (name a b)).symm⟩

theorem applied_eq :
    applied a b = L.sumChange tail term (name a b) :=
  by
    apply Subtype.ext
    change (applyAt a b (𝟙 Γ) (sumElim Γ)).val = name a b ≫ term.val
    rw [apply_beta];rfl

abbrev leftTerm := (lhs a b).first (rest a b) (applied a b)
abbrev nextTerm := (lhs a b).second (rest a b) (applied a b)
abbrev rhs := R'.pull (name a b)
abbrev last := body.pull (R'.lift (name a b))
abbrev secondPair := R'.sumChange body tailTerm (name a b)
abbrev rightTerm := (rhs a b).first (last a b) (secondPair a b)
abbrev proofTerm := (rhs a b).second (last a b) (secondPair a b)

theorem left_value :
    (leftTerm a b).val = name a b ≫ (Rule.lTerm X Y Q).val := by
  rw [leftTerm,applied_eq]
  exact (congrArg Subtype.val (L.first_pull tail term (name a b))).trans
    (congrArg (name a b ≫ ·) (congrArg Subtype.val (Rule.left_beta X Y Q)))

theorem next_value : (nextTerm a b).val = (secondPair a b).val := by
  rw [nextTerm,applied_eq]
  exact (L.second_pull tail term (name a b)).trans
    (congrArg (name a b ≫ ·) (Rule.tail_beta X Y Q))

theorem right_value :
    (rightTerm a b).val = name a b ≫ (Rule.rTerm X Y Q).val :=
  (congrArg Subtype.val (R'.first_pull body tailTerm (name a b))).trans
    (congrArg (name a b ≫ ·) (congrArg Subtype.val (Rule.right_beta X Y Q)))

theorem proof_value :
    (proofTerm a b).val = name a b ≫ (Rule.abstraction X Y Q).val :=
  (R'.second_pull body tailTerm (name a b)).trans
    (congrArg (name a b ≫ ·) (Rule.proof_beta X Y Q))

theorem proof_change (k : Δ ⟶ Γ) :
    (proofTerm (Context.change a k) (Context.change b k)).val = k ≫ (proofTerm a b).val := by
  rw [proof_value,proof_value,name_change,Category.assoc]

end Universal
end Binary
end HomotopyPushout
end RSTT.Triangulated
