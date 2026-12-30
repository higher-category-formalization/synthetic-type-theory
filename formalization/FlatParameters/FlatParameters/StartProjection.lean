import FlatParameters.StartPoint

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Factor.Start
open Script Sorting Selection

def firstType (n : Nat) := entry n piT fun s a p q _ _ =>
  eqv (object s q) a (first s p q)
def firstBody (n : Nat) := lam (unitType n) fun m => lam (qinvType n) fun inv =>
  entry n lam fun s a p q u w =>
    let recov := bin (bin (bin m s a) p q) u w
    bin (bin (bin inv (object s q) a) (first s p q) (sectionAt s a p q w))
      recov (lam a fun x => fst (snd (app w x)))
def firstArgs (n : Nat) := arr (unitType n) (arr (qinvType n) (firstType n))
theorem firstBodyTyped : Every .empty (firstBody 0).read (firstArgs 0).read :=
  verified (t := firstBody 0) (a := firstArgs 0) 80 (by unfold derivable; decide +kernel)



def initial := Expr.two .app (shift 0 (app (firstBody 0) unit).read) (qinvRule 0).read
theorem initialTyped (Γ : Env) : Judges Γ initial (firstType 0).read := by
  have k : Judges Γ (shift 0 (app (firstBody 0) unit).read)
      ((qinvType 0).read.fn (firstType 0).read) := (firstBodyTyped.app unitTyped).closed 0 Γ
  exact k.applyFn (qinv Γ 0)
end Factor.Start
end RSTT.FlatParameters.Derivation
