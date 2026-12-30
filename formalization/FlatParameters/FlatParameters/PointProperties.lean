import FlatParameters.LocalityProp
import FlatParameters.AllTriangles

/-! Propositionality of both point tests, specialized to the actual
walking isomorphism and to comparability in the interval. -/
namespace RSTT.FlatParameters.SubtypeTest
open TT Derivation Categories
set_option maxRecDepth 22000
set_option maxHeartbeats 2100000

def domain : Form := Form.lam Form.I fun i => Form.lam Form.I fun j =>
  TT.disj (Form.le i j) (Form.le j i)
def fixed := Expr.two .app (shift 0 Selection.fixedProof.read) (TT.walking 0)
def varying := evaluate (shift 0 Selection.varyingProof.read) (.basic .interval) (domain 0)

def fixedGoal := (Script.piT (Script.U 0) fun a =>
  isProp (Selection.localAtType (fun _ => embed (TT.walking 0)) a)).read
def varyingGoal := (Script.piT (Script.U 0) fun a =>
  let i : Script := fun _ => .basic .interval
  let p : Script := fun _ => embed (domain 0)
  isProp (Script.piT i fun u => Script.piT i fun v =>
    Selection.localAtType (Sorting.bin p u v) a)).read

theorem fixedTyped (Γ : Env) : Judges Γ fixed fixedGoal :=
  (Selection.fixedTyped.closed 0 Γ).app (closed TT.walking_typed Γ)

theorem varyingTyped (Γ : Env) : Judges Γ varying varyingGoal := by
  have h : Judges Γ (domain 0)
      (Expr.fn (.basic .interval) (.fn (.basic .interval) (.univ 0))) :=
    closed (TT.checked 50 rfl) Γ
  exact ((Selection.varyingTyped.closed 0 Γ).app (.basic .interval)).app h

theorem fixedBeta : Conv fixedGoal (Test.pointwise U rezk) :=
  ((conversion _ _ 75).get (by decide +kernel)).down

theorem varyingBeta : Conv varyingGoal (Test.pointwise U simplicial) :=
  ((conversion _ _ 75).get (by decide +kernel)).down

theorem rezkProp (Γ : Env) : Judges Γ fixed (Test.pointwise U rezk) :=
  (fixedTyped Γ).conv (Test.pointwiseTyped (.typeU 0) (rezkTyped Γ)) fixedBeta

theorem simProp (Γ : Env) : Judges Γ varying (Test.pointwise U simplicial) :=
  (varyingTyped Γ).conv (Test.pointwiseTyped (.typeU 0) (simplicialTyped Γ)) varyingBeta

end RSTT.FlatParameters.SubtypeTest
