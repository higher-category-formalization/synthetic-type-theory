import TriangulatedModel.TruncationRule

/-! # Propositional truncation in open Russell contexts -/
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


abbrev X := Over.mk Universe.generic.{u}
instance : Fibration X.{u}.hom := Universe.fibration
abbrev Z := Rule.T X.{u}
abbrev target := FiberMap.family Z.{u} (𝟙 _)

theorem bounded : target.{u}.d.Bounded := Rule.small X

abbrev outName := target.{u}.d.name bounded
abbrev tag := target.{u}.d.tag bounded
abbrev trunc (a : (universeType Γ).Value) := code (a.val ≫ outName)

theorem trunc_change (a : (universeType Γ).Value) (k : Δ ⟶ Γ) :
    trunc (Context.change a k) = Context.change (trunc a) k :=
  Subtype.ext (Category.assoc _ _ _)

abbrev L := Rule.L X.{u}
abbrev tail := Rule.tail X.{u}
abbrev type := Rule.type X.{u}
abbrev term := Rule.term X.{u}
abbrev value (Γ : Cubes.{u+1}) := type.pull (universeType Γ).coord
abbrev signature (Γ : Cubes.{u+1}) := (universeType Γ).pi (value Γ)

def truncElim (Γ : Cubes.{u+1}) : (signature Γ).Value :=
  (universeType Γ).lam _ (substitute term (universeType Γ).coord)

variable (a : (universeType Γ).Value)

abbrev atName := (universeType Γ).app (value Γ) (truncElim Γ) a

theorem apply_beta : (atName a).val = a.val ≫ term.val := by
  rw [atName,truncElim,Family.app_beta]
  exact (universeType Γ).graph_coord_assoc _ _

abbrev lhs := L.pull a.val
abbrev rest := tail.pull (L.lift a.val)
abbrev applied := L.sumChange tail term a.val
abbrev mapTerm := (lhs a).first (rest a) (applied a)
abbrev laws := (lhs a).second (rest a) (applied a)

theorem applied_eq : (atName a).val = (applied a).val := apply_beta a

theorem map_beta :
    (mapTerm a).val = a.val ≫ (Rule.mapTerm X).val :=
  (congrArg Subtype.val (L.first_pull tail term a.val)).trans
    (congrArg (a.val ≫ ·) (congrArg Subtype.val (Rule.map_beta X)))

abbrev P := Rule.property X.{u}
abbrev D := Rule.body X.{u}
abbrev pair := Rule.pairTerm X.{u}

abbrev property := P.pull a.val
abbrev body := D.pull (P.lift a.val)
abbrev both := P.sumChange D pair a.val
abbrev mereTerm := (property a).first (body a) (both a)
abbrev proofTerm := (property a).second (body a) (both a)

theorem laws_beta : (laws a).val = (both a).val :=
  (L.second_pull tail term a.val).trans (congrArg (a.val ≫ ·) (Rule.tail_beta X))

theorem mere_beta :
    (mereTerm a).val = a.val ≫ (Rule.propertyTerm X).val :=
  (congrArg Subtype.val (P.first_pull D pair a.val)).trans
    (congrArg (a.val ≫ ·) (congrArg Subtype.val (Rule.property_beta X)))

theorem proof_beta :
    (proofTerm a).val = a.val ≫ (Rule.proofTerm X).val :=
  (P.second_pull D pair a.val).trans (congrArg (a.val ≫ ·) (Rule.proof_beta X))

theorem proof_change (k : Δ ⟶ Γ) :
    (proofTerm (Context.change a k)).val = k ≫ (proofTerm a).val := by
  rw [proof_beta,proof_beta]; exact Category.assoc _ _ _

end Universal
end Truncation
end RSTT.Triangulated
