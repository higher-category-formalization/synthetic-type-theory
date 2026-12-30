import Foundation.Semantics.Descent.Soundness
import Diagrams.Geometry.Points
import Diagrams.Split.Comprehension

/-! Cube and face contexts for every split display predicate. -/
namespace RSTT.Simplicial.Split.Geometry
open Ordinary Descent Transfer Transfer.Double Families
universe u
variable {n : Nat} {B : Base theory.bare n}
  {U : Base theory.bare (n+1)} {s t : Point sig n}

theorem compare (d : PointComparison B s t U) :
    substitute d.left = substitute d.right := by
  have h : Holds B (.eq s t) := by cases d <;> assumption
  apply Hom.ext; intro k l z
  apply Subtype.ext; apply funext; intro i
  cases i using Fin.cases with
  | zero => exact trueAt z h
  | succ i => rfl

/-- The first factor merely raises the ambient level. -/
abbrev base (B : Base theory.bare n) := prod Split.terminal.{u} (Families.points B)

def ground (R : Rule.{u}) : Ground theory.bare (Split.split R) where
  ob B := base.{u} B
  act f := Families.base _ (substitute f)
  proof _ _ := rfl
  unit _ := rfl
  comp f g := by rw [substitute_comp]; rfl
  point d := by rw [compare d]

variable {R : Rule.{u}}

theorem telescope (d : PointComparison B s t U)
    {X : Double.{u}} (T : (Split.split R).Tel (base U) X) :
    T.rebase ((ground R).act d.left) = T.rebase ((ground R).act d.right) :=
  congrArg T.rebase ((ground R).point d)

theorem mixed {X : Double.{u}} (T : (Split.split R).Tel (base U) X)
    (d : PointComparison B s t U) (Y : Double.{u}) (u : Hom Y (base B)) (v : Hom Y X)
    (e : Hom.comp ((ground R).act d.right) u = (show Hom _ _ from T.proj).comp v) :
    let K := T.rebase ((ground R).act d.left)
    ∃ h : Hom Y K.total, Hom.comp K.suffix.proj h = u ∧ Hom.comp K.map h = v ∧
      ∀ z : Hom Y K.total, Hom.comp K.suffix.proj z = u → Hom.comp K.map z = v → z = h :=
  (T.cartesian ((ground R).act d.left)).factor u v
    ((congrArg (fun f => Hom.comp f u) ((ground R).point d)).trans e)

end RSTT.Simplicial.Split.Geometry
