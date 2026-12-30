import FlatParameters.SliceLeft

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Slice
open Script Sorting Selection

def frontType (n : Nat) := data n piT fun s a p f =>
  eqv (fixedB s p f) (aim s p f) (front n s a p f)
def frontBody (n : Nat) := lam (leftType n) fun k => lam (rightType n) fun m =>
  lam (qinvType n) fun inv => data n lam fun s a p f =>
    let op := bin (bin inv (fixedB s p f) (aim s p f)) (front n s a p f) (restore n s a p f)
    bin op (bin (bin k s a) p f) (bin (bin m s a) p f)
def frontArgs (n : Nat) := arr (leftType n) (arr (rightType n) (arr (qinvType n) (frontType n)))
theorem frontBodyTyped : Every .empty (frontBody 0).read (frontArgs 0).read :=
  verified (t := frontBody 0) (a := frontArgs 0) 80 (by unfold derivable; decide +kernel)



def frontStep := bin (frontBody 0) left right
theorem stepTyped : Every .empty frontStep.read (Script.arr (qinvType 0) (frontType 0)).read :=
  (frontBodyTyped.app leftTyped).app rightTyped
def projection := Expr.two .app (shift 0 frontStep.read) (qinvRule 0).read
theorem projectionTyped (Γ : Env) : Judges Γ projection (frontType 0).read := by
  have k : Judges Γ (shift 0 frontStep.read)
      ((qinvType 0).read.fn (frontType 0).read) := stepTyped.closed 0 Γ
  exact k.applyFn (qinv Γ 0)
end Slice
end RSTT.FlatParameters.Derivation
