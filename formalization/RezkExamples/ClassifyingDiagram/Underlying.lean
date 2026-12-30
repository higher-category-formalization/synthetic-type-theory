import ClassifyingDiagram.Comparison
import ClassifyingDiagram.Vertical

/-!
# A direct left fibration for the underlying set of finite pointed sets

The total category has finite pointed sets with a second, unconstrained
marking. Its arrows preserve both markings. The mark can be the basepoint.
The map of complete Segal spaces is induced by forgetting this second mark.
-/
namespace RSTT.ClassifyingDiagram
open CategoryTheory Opposite LeanFormalizations.CompleteSegalSpaces
open scoped _root_.Simplicial MonoidalCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

namespace Pointed
open RSTT.Simplicial.Transfer.FinStar

def underlying : SetFamily Size where
  el := Elem
  act f := Based.act f
  unit _ _ := rfl
  comp _ _ _ := rfl

def names : Names one underlying where
  identify := identify
  natural _ _ := rfl

def totalComparison : total one ≅ diagram (Elements underlying) := names.comparison

theorem total_complete :
    IsCompleteSegalSpaceSpec (diagram (Elements underlying)) :=
  complete (Elements underlying)

abbrev forgetMark : Elements underlying ⥤ Size := drop underlying

theorem forgetMark_left : IsReedyLeftFibration (onFunctor forgetMark) :=
  names.left

theorem total_over :
    totalComparison.hom ≫ onFunctor forgetMark = forget := names.over_base

/-- The actual marked diagram remembers the point transported from the
initial corner, even when marking the basepoint itself. -/
theorem marked {m n : ℕ} (D : G m n) (x : Elem (D.obj (0,0))) (p : Index m n) :
    let s := ((totalComparison.hom.app (op ⦋m⦌)).app (op ⦋n⦌)) (load D x)
    let E := grids (Elements underlying) m n s
    (show underlying.pointing from E.obj p) = ⟨D.obj p,(arrow D p).act x⟩ := by
  change (show underlying.pointing from
    (grids _ m n (names.compareCells m n (over one D (Based.name x)))).obj p) = _
  rw [Names.compare_over]
  rfl

end Pointed

end
end RSTT.ClassifyingDiagram
