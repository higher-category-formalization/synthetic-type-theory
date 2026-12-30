import FlatParameters.EdgeBase

/-! Change the fixed-side path into its pointwise identifications,
and read the marked diagonal at the origin. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

namespace Outer
open ShortEdges (Frame applyFrame)
open Promotion

def taggedTest := inputs all fun d a x =>
  isEquiv (side d a x) (tagged d a x) (fromPath d a x)
def tagBody := lam Matching.totalOn fun tot => lam Relative.strong fun ext =>
  inputs lam fun d a x =>
    let b := triangles d a
    let f := edge d x
    let p := lam b fun t => eq (d.first t) f
    let q := lam b fun t => Relative.links d.i (d.first t) f
    let u := lam b fun t => Relative.pointwise d.i (edge d a) (d.first t) f
    five tot b p q u (lam b fun t => four ext d.i (edge d a) (d.first t) f)
def tagArgs := arr Matching.totalOn (arr Relative.strong taggedTest)
theorem tagChecked : Every .empty (tagBody 0) (tagArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def tagOp := evaluate (tagBody 0) (totalProof 0) strongProof.read
theorem tagTyped (Γ : Env) : Judges Γ tagOp (taggedTest 0) := by
  have k : Judges Γ (tagBody 0) (tagArgs 0) := tagChecked.closed 0 Γ
  have e : Judges Γ strongProof.read (Relative.strong 0) := Relative.strongChecked.closed 0 Γ
  exact (k.app (Matching.totalReady Γ)).app e

def pointTest := inputs all fun d a x =>
  isEquiv (along d a x) (pointed d a x) (pointMap d a x)
def pointBody := lam Matching.pointType fun read =>
  inputs lam fun d a x => two (applyFrame read d) (diag d a) (diag d x)
theorem pointChecked : Every .empty (pointBody 0) (arr Matching.pointType pointTest 0) :=
  validate (by unfold accepts; decide +kernel)
def pointOp := Expr.two .app (pointBody 0) Matching.pointOp
theorem pointTyped (Γ : Env) : Judges Γ pointOp (pointTest 0) := by
  have h : Judges Γ (pointBody 0) (arr Matching.pointType pointTest 0) := pointChecked.closed 0 Γ
  exact h.app (Matching.pointTyped Γ)

end Outer

end RSTT.FlatParameters.Derivation.EdgeComposition
