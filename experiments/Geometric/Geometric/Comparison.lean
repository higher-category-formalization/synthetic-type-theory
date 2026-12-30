import Geometric.Coordinates

/-!
# Geometric retraction of horn inclusions

For every inner vertex, the ordinary horn inclusion is a retract of
its pushout product with the 2-horn inclusion. Both squares, including
their sources, are then transported to the actual Foundation shapes.
-/
namespace RSTT.Simplicial.Transfer.Geometric
open Weighted Ordinary

universe u v w x

/-- A retract in the category of arrows of simplicial sets. -/
structure Retract {A B C D : Space} (i : Map A B) (j : Map C D) where
  cut : Map D B
  diagonal : Map B D
  rimCut : Map C A
  rimDiagonal : Map A C
  cut_comm : ∀ {n} (z : C.level n), cut.app (j.app z) = i.app (rimCut.app z)
  diagonal_comm : ∀ {n} (z : A.level n), diagonal.app (i.app z) = j.app (rimDiagonal.app z)
  fixed : ∀ {n} (z : B.level n), cut.app (diagonal.app z) = z
  rimFixed : ∀ {n} (z : A.level n), rimCut.app (rimDiagonal.app z) = z

namespace Retract
variable {A B C D A' B' C' D' : Space}
  {i : Map A B} {j : Map C D} {i' : Map A' B'} {j' : Map C' D'}

def change (r : Retract i j) (a : Square i i') (b : Square j j') : Retract i' j' where
  cut := a.target.toMap.comp (r.cut.comp b.target.inv)
  diagonal := b.target.toMap.comp (r.diagonal.comp a.target.inv)
  rimCut := a.source.toMap.comp (r.rimCut.comp b.source.inv)
  rimDiagonal := b.source.toMap.comp (r.rimDiagonal.comp a.source.inv)
  cut_comm z := by
    have h : b.target.inv.app (j'.app z) = j.app (b.source.inv.app z) := (swap b).comm z
    exact (congrArg a.target.toMap.app ((congrArg r.cut.app h).trans (r.cut_comm _))).trans
      (a.comm _)
  diagonal_comm z := by
    have h : a.target.inv.app (i'.app z) = i.app (a.source.inv.app z) := (swap a).comm z
    exact (congrArg b.target.toMap.app ((congrArg r.diagonal.app h).trans
      (r.diagonal_comm _))).trans (b.comm _)
  fixed z := by
    exact (congrArg a.target.toMap.app ((congrArg r.cut.app (b.target.left _)).trans
      (r.fixed (a.target.inv.app z)))).trans (a.target.right z)
  rimFixed z := by
    exact (congrArg a.source.toMap.app ((congrArg r.rimCut.app (b.source.left _)).trans
      (r.rimFixed (a.source.inv.app z)))).trans (a.source.right z)

end Retract

variable {d : Nat} (j : Fin (d+1))

abbrev unionMap := ((hornPart j).cross inner).into

def ordinal (lo : 0 < j.val) (hi : j.val < d) :
    Retract (hornPart j).into (unionMap j) where
  cut := ⟨fun z => Clamp.cut j z.1 z.2, fun _ _ => rfl⟩
  diagonal := ⟨fun a => (a, (Clamp.classify j).comp a), fun _ _ => rfl⟩
  rimCut := {
    app := fun z => ⟨Clamp.cut j z.val.1 z.val.2, Or.elim z.property
      (fun h => Clamp.left_horn j h z.val.2) (Clamp.right_horn j lo hi z.val.1)⟩
    nat := fun _ _ => rfl }
  rimDiagonal := {
    app := fun a => ⟨(a.val, (Clamp.classify j).comp a.val), Or.inl a.property⟩
    nat := fun _ _ => rfl }
  cut_comm _ := rfl
  diagonal_comm _ := rfl
  fixed z := Clamp.section_law j z
  rimFixed z := Subtype.ext (Clamp.section_law j z.val)

/-- The actual RSTT inclusion is a pushout product in the displayed order. -/
abbrev smallMap := inclusion (hornInSimplex d j)
abbrev largeMap := inclusion (pushIncl (hornInSimplex d j) horn₂₁InSimplex)

def present : Presentation (hornPart j) (hornInSimplex d j) :=
  ⟨Simplex.iso d,fun a => ((Faces.except j).test a).symm⟩

def productSquare : Square (unionMap j) (largeMap j) :=
  ((present j).cross Presentation.horn).square

def actual (lo : 0 < j.val) (hi : j.val < d) :
    Retract (smallMap j) (largeMap j) :=
  (ordinal j lo hi).change (present j).square (productSquare j)

end RSTT.Simplicial.Transfer.Geometric
