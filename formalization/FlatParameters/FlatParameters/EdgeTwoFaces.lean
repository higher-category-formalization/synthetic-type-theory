import FlatParameters.EdgeComparison
import FlatParameters.EdgeInner

/-! The right edge and the diagonal are both sections of the second
projection of the simplex. Use them in the common restriction comparison. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

open Promotion.DiagramTest (P)
open Matching (iffT)
def height := lam TT.simplex fun z => fst (snd z)
def idLine := lam I id
theorem edge12Typed (Γ : Env) : Judges Γ (TT.edge12 0) (arr I TT.simplex 0) :=
  closed (TT.checked 130 (by decide +kernel)) Γ
theorem heightTyped (Γ : Env) : Judges Γ (height 0) (arr TT.simplex I 0) :=
  Triangle.columnTyped Γ
theorem rightOne (Γ : Env) : Judges Γ (refl idLine 0) (unit I TT.edge12 height 0) := by
  have a : Judges Γ (idLine 0) (arr I I 0) := .lam (.basic .interval) Judges.here
  have b : Judges Γ (unit I TT.edge12 height 0) (.univ 0) :=
    closed (TT.checked 130 (by decide +kernel)) Γ
  exact a.refl.conv b ((conversion _ _ 40).get (by decide +kernel)).down
theorem diagOne (Γ : Env) : Judges Γ (refl idLine 0) (unit I TT.diagonal height 0) := by
  have a : Judges Γ (idLine 0) (arr I I 0) := .lam (.basic .interval) Judges.here
  have b : Judges Γ (unit I TT.diagonal height 0) (.univ 0) :=
    closed (TT.checked 130 (by decide +kernel)) Γ
  exact a.refl.conv b ((conversion _ _ 40).get (by decide +kernel)).down

def withEdges (i b j k v p o : Form) :=
  all (arrow b) fun d => all (rows b d) fun t =>
  arr (tests i o b j v d t) (arr (tests i o b k v d t)
    (iffT (onEdge i j p d t) (onEdge i k p d t)))
def baseFaces := withEdges I TT.simplex TT.edge12 TT.diagonal height P uses
def pairOp := evaluate (evaluate sectionsOp (TT.simplex 0) (height 0)) (TT.edge12 0) (TT.diagonal 0)
def pairType := (unit I TT.edge12 height 0).fn ((unit I TT.diagonal height 0).fn (baseFaces 0))
theorem pairTyped (Γ : Env) : Judges Γ pairOp pairType := by
  have e := (comparisonTyped Γ).app (Triangle.shapeTyped Γ)
  exact ((e.app (heightTyped Γ)).app (edge12Typed Γ)).app (MarkedRows.diagonalTyped Γ)
def facesOp := evaluate pairOp (refl idLine 0) (refl idLine 0)
theorem facesTyped (Γ : Env) : Judges Γ facesOp (baseFaces 0) :=
  ((pairTyped Γ).applyFn (rightOne Γ)).applyFn (diagOne Γ)

end RSTT.FlatParameters.Derivation.EdgeComposition
