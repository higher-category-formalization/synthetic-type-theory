import FlatParameters.Covariance
import FlatParameters.Closed
import FlatParameters.MixedInputs

/-! Apply the general proof to the actual interval and initial vertex
from the triangulated syntax. -/
namespace RSTT.FlatParameters.Space
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

def universe₀ := Expr.univ 0
def edges := universe₀.power
def test := Form.lam (Form.pow (Form.U 0)) TT.covLift 0
def raw := TT.covLift (Form.free 0) 1
def proof := evaluate (Derivation.shift 0 Derivation.covProof.read)
  (.basic .interval) (.basic .lo)
def amazing := Transpose.predicate universe₀ test

theorem testTyped (Γ : Env) : Judges Γ test (edges.fn universe₀) :=
  closed TT.covLift_typed Γ

theorem rawTyped (Γ : Env) : Judges (Γ.bind edges) raw universe₀ := by
  exact ofOld (g:=[edges]) (TT.checked 45 rfl) (Extends.empty.bind _)

theorem rawProp (Γ : Env) : Judges Γ proof (.bind .pi edges (Test.prop raw)) := by
  have v := Derivation.covTyped.closed 0 Γ
  exact (v.app (.basic .interval)).app (.basic .lo)

theorem testProp (Γ : Env) : Judges Γ proof (Test.pointwise edges test) := by
  apply (rawProp Γ).conv (Test.pointwiseTyped (Judges.typeU 0).power (testTyped Γ))
  apply Conv.bind (.refl _)
  apply Test.propCongr
  exact (Ext.familyBeta edges raw).symm

theorem amazingTyped (Γ : Env) : Judges Γ amazing (universe₀.fn (.univ 1)) :=
  Mixed.predicateTyped (.typeU 0) (testTyped _)

def unique := Mixed.predicateProof 0 universe₀ test proof
theorem amazingProp (Γ : Env) : Judges Γ unique (Test.pointwise universe₀ amazing) :=
  Mixed.predicateProp (.typeU 0) (testTyped _) (testProp _)

end RSTT.FlatParameters.Space
