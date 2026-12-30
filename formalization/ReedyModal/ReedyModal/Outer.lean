import ReedyModal.Locked

/-! Elimination under either outer annotation. A second flat annotation
retains an objectwise fibration, enough for the generic elimination problem.
The modal type itself always uses the fibrant factor. -/
open CategoryTheory HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Transfer.Geometric Families.Covariant Inverse Transport
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

namespace Resolved
variable {B E X Y : Double.{u}} {p : Hom E B}
open OpenCodes.Geometry

local instance kanOuter : ModelCategory SSet.{u} := HigherToposTheory.kanQuillenModelCategory
namespace Introduction

def outer (R : Introduction p) : Introduction (flatMap p) where
  total := flat R.total
  unit := flatMap R.unit
  drop := flatMap R.drop
  triangle := congrArg flatMap R.triangle
  mono := by
    have hm := (NatTrans.mono_iff_mono_app _).mp R.mono
    apply (NatTrans.mono_iff_mono_app _).mpr
    exact fun _ => hm (_root_.Opposite.op (SimplexCategory.mk 0))
  weak := by
    apply (HigherToposTheory.diagramWeakEquivalences_iff _).mpr
    exact fun _ => (HigherToposTheory.diagramWeakEquivalences_iff _).mp R.weak
      (_root_.Opposite.op (SimplexCategory.mk 0))

end Introduction
namespace Lock
variable {V : Double.{u}} (R : Replacement (flatMap p)) (m : Hom Y V)

theorem ordinary_elim (hp : Fib p) (hm : Fib m) :
    Nonempty (R.toIntroduction.Solution m) :=
  R.toIntroduction.solvable m (flat_fib (p := p) hp) (componentwise R.fib) hm

theorem locked_elim (hp : Fib p) (hm : Fib m) :
    Nonempty (R.toIntroduction.outer.Solution m) :=
  R.toIntroduction.outer.solvable m (flat_fib (p := p) hp) (flat_fib R.fib) hm

variable {a : Hom (Q X) B}

def intro (t : Sec p a) : Sec R.drop (ascend a) :=
  ⟨R.unit.comp (annotate t).map,
    (congrArg (fun h => Hom.comp h (annotate t).map) R.triangle).trans (annotate t).lies⟩

theorem intro_pull (t : Sec p a) (g : Hom Y X) :
    (intro R (t.pull (action g))).map = (intro R t).map.comp g :=
  congrArg R.unit.comp (annotate_pull t g)

theorem intro_square (t : Sec p a) :
    (R.toIntroduction.introAt (ascend a)).comp (graph (annotate t)) = graph (intro R t) := rfl

/-- The branch under a second flat lock is over the *same* variable
display, by strict idempotence of horizontal restriction. -/
theorem double_annotation :
    flatMap (flatMap p) = flatMap p := rfl

end Lock
end Resolved
end
end RSTT.Simplicial.DirectedUniverse.Modal
