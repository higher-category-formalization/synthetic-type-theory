import FlatParameters.ShortEdgesCorner

/-! A filler with both edge comparisons and their common
corner. The input path is retained as the indicated edge of the
square. -/

namespace RSTT.FlatParameters.Derivation.ShortEdges
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

def together := lam overlapType fun choose => lam joinedType fun assemble =>
  lam atCornerType fun read =>
  cases lam fun d a f g p => lam (d.inner a) fun e =>
    let w := four (applyFrame choose d) a f g p
    let z := five (applyFrame assemble d) a f g (fst w) e
    let l := app (six (applyFrame read d) a f g p w (fst z)) (snd z)
    pair (d.lifted a f g p) (fst z) l
def togetherType := cases all fun d a f g p => arr (d.inner a) (d.lifted a f g p)
def togetherArgs := arr overlapType (arr joinedType (arr atCornerType togetherType))
theorem togetherChecked : Every .empty (together 0) (togetherArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def togetherOp := Expr.two .app (evaluate (together 0) (overlapProof 0) joinedOp) (cornerOp 0)
theorem togetherTyped (Γ : Env) : Judges Γ togetherOp (togetherType 0) := by
  have k : Judges Γ (together 0) (togetherArgs 0) := togetherChecked.closed 0 Γ
  have l : Judges Γ (overlapProof 0) (overlapType 0) := overlapChecked.closed 0 Γ
  have h : Judges Γ (cornerOp 0) (atCornerType 0) := cornerReady.closed 0 Γ
  exact ((k.app l).app (joinedTyped Γ)).app h

end RSTT.FlatParameters.Derivation.ShortEdges
