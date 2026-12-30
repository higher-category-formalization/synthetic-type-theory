import FlatParameters.FactorRetract

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Factor
open Script Sorting Selection

def diagType (n : Nat) := entry n piT fun s _ p q _ _ =>
  eqv (marked s p q) s (readDiag s p q)
def diag (n : Nat) := lam (retractType n) fun m => lam (qinvType n) fun inv =>
  entry n lam fun s a p q u w =>
    let recov := bin (bin (bin m s a) p q) u w
    bin (bin (bin inv (marked s p q) s) (readDiag s p q) (put s p q w))
      recov (lam s refl)
def diagArgs (n : Nat) := arr (retractType n) (arr (qinvType n) (diagType n))
theorem diagTyped : Every .empty (diag 0).read (diagArgs 0).read :=
  verified (t := diag 0) (a := diagArgs 0) 80 (by unfold derivable; decide +kernel)



def diagonal := Expr.two .app (shift 0 (app (diag 0) retract).read) (qinvRule 0).read
theorem diagonalTyped (Γ : Env) : Judges Γ diagonal (diagType 0).read := by
  have m : Judges Γ (shift 0 (app (diag 0) retract).read)
      ((qinvType 0).read.fn (diagType 0).read) := (diagTyped.app retractTyped).closed 0 Γ
  exact m.applyFn (qinv Γ 0)

end Factor
end RSTT.FlatParameters.Derivation
