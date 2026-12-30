import UniverseBridge
import LeanFormalizations.CompleteSegalSpaces.ReedyTerminalMaps

/-! Fibrancy of codes is independent of the fibration condition on
the generic map. The terminal map has to be moved to Type u first. -/
open CategoryTheory Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces

namespace RSTT.Simplicial.Transfer.Reedy
open Double
universe u


open Families Families.Universe Limits

def unitObject : Double.{u} where
  level _ _ := ULift.{u} Unit
  pull _ _ z := z
  id _ := rfl
  comp _ _ _ _ _ := rfl

def terminalMap (X : Double.{u}) : Hom X unitObject.{u} :=
  ⟨fun _ => ⟨()⟩, fun _ _ _ => rfl⟩

def terminalObj : IsTerminal (obj unitObject.{u}) :=
  IsTerminal.ofUniqueHom (fun X =>
    express (terminalMap (dataOf X))) (by
      intro X f
      apply NatTrans.ext; funext i; apply NatTrans.ext; funext j
      apply ConcreteCategory.hom_ext; intro x
      exact (show ∀ a b : ULift.{u} Unit, a = b from fun _ _ => Subsingleton.elim _ _) _ _)

theorem fibrant (X : Double.{u}) :
    IsReedyFibrant (obj X) ↔ HornTest (Families.unique X) := by
  let c : Comparison (terminalMap X) (Families.unique X) :=
    ⟨⟨.id _,.id _,fun _ => rfl,fun _ => rfl⟩,
     ⟨Families.unique _,⟨fun _ => ⟨()⟩,fun _ _ _ => rfl⟩,fun _ => by rfl,fun _ => rfl⟩,fun _ => rfl⟩
  rw [← isReedyFibration_iff_isReedyFibrant_of_isTerminal terminalObj (map (terminalMap X)),
    ← hornTest]
  exact ⟨fun h m n j => (c.lifts _).mp (h m n j), fun h m n j => (c.lifts _).mpr (h m n j)⟩

theorem codes_fibrant :
    IsReedyFibrant (obj (Tests.codes.{u} horns)) ↔
      ∀ m n j, Tests.ExtendsAll.{u} horns (hornMap m n j) :=
  (fibrant _).trans (code_fibrancy horns)

theorem classify_codes :
    Nonempty (Classification (Families.unique (Tests.codes.{u} horns)) (Tests.family.{u+1} horns)) ↔
      IsReedyFibrant (obj (Tests.codes.{u} horns)) :=
  (internal_iff horns).trans codes_fibrant.symm

end RSTT.Simplicial.Transfer.Reedy
