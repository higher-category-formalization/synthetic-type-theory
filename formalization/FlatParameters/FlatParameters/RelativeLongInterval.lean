import FlatParameters.RelativeLong

namespace RSTT.FlatParameters.Derivation.Relative.Shift
open TT TT.Form TT.Induction Disjunction Horn Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

/-! Both short-edge tail conditions imply the clipping identity
on the long edge. All operations are now those of the interval. -/

def applyLaws (f : Expr) := evaluate (evaluate (specialize f) Lattice.twice joinB)
  meetH (.basic .joinAbsorb)

def long := applyLaws longOp
def longStatement :=
  all (U 0) fun t => arr (TT.segal t)
  (all (arr TT.simplex t) fun h => all Form.I fun i =>
  arr (tail Form.I Form.hi Lattice.join TT.edge01 h i)
    (arr (tail Form.I Form.hi Lattice.join TT.edge12 h i)
      (clippedEdge Form.I meet TT.diagonal h i)))

theorem longResult (Γ : Env) : Judges Γ long (longStatement 0) := by
  have h := ((((((((longTyped Γ).app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .intervalSet)).app (.basic .botLe)).app (.basic .leTop)).app
    (.basic .orderUnique)
  have k := (((h.app (.basic .leSelf)).app (.basic .join)).app (aboveTyped Γ)).app (joinHTyped Γ)
  exact (((k.app (twiceTyped Γ)).app (joinBTyped Γ)).app (meetHTyped Γ)).app (.basic .joinAbsorb)

end RSTT.FlatParameters.Derivation.Relative.Shift
