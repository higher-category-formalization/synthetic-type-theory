import FlatParameters.EdgeInnerApply

/-! The right-edge restriction, with the bottom section fixed, for an arbitrary dependent triangle. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (orth rows slice)
open MarkDistribution (mark)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000


def rightRule := all (arr TT.simplex (U 0)) fun d => all (all TT.simplex (app d)) fun t =>
  arr (orth TT.horn TT.simplex TT.incl d)
    (orth I TT.simplex TT.edge12 (lam TT.simplex fun z =>
       mark (eq (fst (snd z)) lo) (app d z) (app t z)))

def rightOp := Expr.bind .lam (arr TT.simplex (U 0) 0)
  (.bind .lam (rows TT.simplex Inner.D 1) Inner.both)
theorem rightTyped (Γ : Env) : Judges Γ rightOp (rightRule 0) := by
  have k := (Triangle.shapeTyped Γ).fn (.typeU 0)
  have a : Judges (Γ.bind (arr TT.simplex (U 0) 0)) (rows TT.simplex Inner.D 1) (.univ 0) :=
    .pi (Triangle.shapeTyped _) (Display.evalTyped (Judges.here (a:=arr TT.simplex (U 0) 0)))
  exact .lam k (.lam a (Inner.finalTyped Γ))

end RSTT.FlatParameters.Derivation.EdgeComposition
