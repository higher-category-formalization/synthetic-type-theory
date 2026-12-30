import FlatParameters.DiagonalCut

/-! Apply the internal term at the identity and at a constant
interval map. The first example cuts at the initial vertex. -/
namespace RSTT.FlatParameters.Derivation.DiagonalCutClient
open TT TT.Form RelativeGluing

def test (d : Form) := orth I TT.simplex TT.diagonal d
def target (k : Form) := all (arr TT.simplex (U 0)) fun d =>
  arr (all TT.simplex fun z => TT.simplicial (app d z))
    (arr (test d) (test (lam TT.simplex fun z =>
      arr (eq (app k (fst z)) lo) (app d z))))

variable {Γ : Env} {v : Expr}

example (hv : Judges Γ v (GluingHorn.LocalCut.localUnary 0)) :
    Judges Γ (.two .app (diagonalCutOp v) (lam I id 0)) (target (lam I id) 0) :=
  (diagonalCutTyped hv).app (.lam (.basic .interval) .here)

example (hv : Judges (Γ.lock LICS.Mode.flat) v (GluingHorn.LocalCut.localUnary 0)) :
    Judges (Γ.lock LICS.Mode.flat) (.two .app (diagonalCutOp v) (lam I (fun _ => lo) 0))
      (target (lam I (fun _ => lo)) 0) :=
  (diagonalCutTyped hv).app (.lam (.basic .interval) (.basic .lo))

end RSTT.FlatParameters.Derivation.DiagonalCutClient
