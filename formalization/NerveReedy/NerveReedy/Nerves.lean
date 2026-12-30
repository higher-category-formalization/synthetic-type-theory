import NerveReedy.Constant
import Reedy.Left
import FamilyTransfer.LiftsComparison.Elements

/-!
# The ordinary nerve and the left fibration of a family of sets

Only discreteness in the vertical direction enters the matching tests.
The strict lift of elements is used once, for the horizontal initial face.
-/
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.Split.NerveReedy
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open Transfer Transfer.Double Transfer.Reedy Transfer.NerveYoneda
open Families Families.Covariant

theorem horizontal (K : Space.{u}) : Vertical (obj (horiz K)) := by
  intro d e e' j
  let a := (obj (horiz K)).obj d
  have w : a.map j = (𝟙 (K.level d.unop.len)) := by
    apply ConcreteCategory.hom_ext
    intro z
    exact K.id z
  change IsIso (a.map j)
  rw [w]
  exact ⟨𝟙 (K.level d.unop.len),rfl,rfl⟩

theorem elements {C : Transfer.Cat.{u,u}} (F : Family.{u,u,u} C) :
    Vertical (obj F.total) := by
  intro d e e' j
  let a := (obj F.total).obj d
  have w : a.map j = (𝟙 (F.String d.unop.len)) := by
    apply ConcreteCategory.hom_ext
    intro z
    exact Family.pull_id z
  change IsIso (a.map j)
  rw [w]
  exact ⟨𝟙 (F.String d.unop.len),rfl,rfl⟩

theorem fibrant (C : Transfer.Cat.{u,u}) : IsReedyFibrant (obj C.object) :=
  base (horizontal C.nerve)

theorem total_fibrant {C : Transfer.Cat.{u,u}} (F : Family.{u,u,u} C) :
    IsReedyFibrant (obj F.total) :=
  base (elements F)

theorem reedy {C : Transfer.Cat.{u,u}} (F : Family.{u,u,u} C) :
    IsReedyFibration (map F.π) :=
  projection _ (elements F) (horizontal C.nerve)

theorem strict {X Y : Double.{u}} (p : Hom X Y)
    (h : IsReedyFibration (map p)) (s : Strict p) :
    IsReedyLeftFibration (map p) :=
  (a29_test p h).mp ((rectangleTest (a29 p)).mp s.test)

theorem left {C : Transfer.Cat.{u,u}} (F : Family.{u,u,u} C) :
    IsReedyLeftFibration (map F.π) :=
  strict _ (reedy F) (LiftComparison.Elements.witness F)

end
end RSTT.Simplicial.Split.NerveReedy
