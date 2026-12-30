import FlatParameters.HornUniqueness
import FlatParameters.InnerTriangle

/-! The concrete horn inclusion in the syntactic inner test. -/
namespace RSTT.FlatParameters.Triangle
open TT Derivation
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

def horn := TT.horn 0
def incl := TT.incl 0
def propProof := Expr.two .app
  (evaluate (shift 0 Sorting.uniqueRestriction.read) shape horn) incl

def rawProp := (Script.piT (Script.arr (fun _ => embed shape) (Script.U 0)) fun d =>
  isProp (Sorting.innerOn (fun _ => embed shape) (fun _ => embed horn)
    (fun _ => embed incl) d)).read

theorem rawTyped (Γ : Env) : Judges Γ propProof rawProp := by
  have t : Judges Γ horn (.univ 0) := closed (TT.checked 65 rfl) Γ
  have k : Judges Γ incl (horn.fn shape) := closed TT.horns Γ
  have v := Sorting.uniqueRestrictionTyped.closed 0 Γ
  exact ((v.app (shapeTyped Γ)).app t).app k

theorem propConversion : Conv rawProp (Test.pointwise (shape.fn U) hornTest) :=
  ((conversion _ _ 60).get (by decide +kernel)).down

theorem hornProp (Γ : Env) : Judges Γ propProof (Test.pointwise (shape.fn U) hornTest) :=
  (rawTyped Γ).conv (Test.pointwiseTyped ((shapeTyped Γ).fn (.typeU 0)) (hornTestTyped Γ))
    propConversion

end RSTT.FlatParameters.Triangle
