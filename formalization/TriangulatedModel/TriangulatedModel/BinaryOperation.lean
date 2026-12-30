import TriangulatedModel.BinaryUniversal

/-! # Abstracting the coproduct operation over both small types -/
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


abbrev A (Γ : Cubes.{u+1}) := universeType Γ
abbrev D (Γ : Cubes.{u+1}) := universeType (A Γ).total

abbrev pair (Γ : Cubes.{u+1}) : (D Γ).total ⟶ base.{u} :=
  prod.lift ((D Γ).projection ≫ (A Γ).coord) (D Γ).coord

abbrev value (Γ : Cubes.{u+1}) := type.pull (pair Γ)
abbrev result (Γ : Cubes.{u+1}) := (D Γ).pi (value Γ)
abbrev signature (Γ : Cubes.{u+1}) := (A Γ).pi (result Γ)
def sumElim (Γ : Cubes.{u+1}) : (signature Γ).Value :=
  (A Γ).lam _ ((D Γ).lam _ (substitute term (pair Γ)))

theorem open_beta (Γ : Cubes.{u+1}) :
    (D Γ).body _ ((A Γ).body _ (sumElim Γ)) = substitute term (pair Γ) := by
  rw [sumElim,Context.Family.beta,Context.Family.beta]

variable (a b : (universeType Δ).Value) (k : Δ ⟶ Γ)

def enterA : Δ ⟶ (A Γ).total :=
  (A Γ).pair k ⟨a.val,terminalIsTerminal.hom_ext _ _⟩

def enter : Δ ⟶ (D Γ).total :=
  (D Γ).pair (enterA a k) ⟨b.val,terminalIsTerminal.hom_ext _ _⟩

@[reassoc] theorem enter_name : enter a b k ≫ pair Γ = name a b := by
  rw [pair,Limits.prod.comp_lift,← Category.assoc]
  rw [enter,Context.Family.pair_projection,Context.Family.pair_coord]
  have e : enterA a k ≫ (A Γ).coord = a.val := (A Γ).pair_coord k _
  exact congrArg (fun v => prod.lift v b.val) e

def applyAt (f : (signature Γ).Value) : (type.pull (name a b)).Value :=
  ⟨enter a b k ≫ ((D Γ).body _ ((A Γ).body _ f)).val,by
    change (_ ≫ _) ≫ (value Γ).d.p = name a b ≫ type.name
    rw [Category.assoc,((D Γ).body _ ((A Γ).body _ f)).2]
    exact enter_name_assoc a b k _⟩

theorem apply_beta : applyAt a b k (sumElim Γ) = substitute term (name a b) := by
  apply Subtype.ext
  change enter a b k ≫ ((D Γ).body _ ((A Γ).body _ (sumElim Γ))).val = name a b ≫ term.val
  rw [open_beta]
  exact enter_name_assoc a b k _

theorem apply_change {C : Cubes.{u+1}} (j : C ⟶ Δ) :
    (applyAt (Context.change a j) (Context.change b j) (j ≫ k) (sumElim Γ)).val =
      j ≫ (applyAt a b k (sumElim Γ)).val := by
  rw [apply_beta,apply_beta]
  exact (congrArg (· ≫ term.val) (name_change a b j)).trans (Category.assoc _ _ _)

end Universal
end Binary
end HomotopyPushout
end RSTT.Triangulated
