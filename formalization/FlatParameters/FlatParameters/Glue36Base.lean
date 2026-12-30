import FlatParameters.Glue36BaseUnit

/-! The chosen transport from zero to zero is pointwise the identity. -/
namespace RSTT.FlatParameters.Derivation.Glue36.Open
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

def baseOp := Boundary.apply2 (.bind .lam (x 5) (Boundary.contraction false))

theorem baseTyped (Γ : Env) (n : Nat) : Judges (context Γ n) baseOp
    ((Categories.pointRezk (base 3) (a 3)).fn
      ((Triangle.inner (base 3) (a 3)).fn (baseLaw x a w 3))) :=
  .lam (Boundary.rezTyped Γ n) (.lam (Boundary.innerTyped Γ n)
    (.lam (Boundary.xTyped Γ n) (Boundary.unitTyped Γ n false)))

end RSTT.FlatParameters.Derivation.Glue36.Open
