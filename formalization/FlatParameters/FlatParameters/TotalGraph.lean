import FlatParameters.TotalBranch

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace TotalContraction
open Script TotalReflection

def graphType (n : Nat) := graph n (decoder n) (encoder n)
def graphAt (n : Nat) := asT (start n) (graphType n)
theorem graphAtChecked0 : Every .empty (graphAt 0).read (graphType 0).read :=
  verified (t:=graphAt 0) (a:=graphType 0) 100 (by unfold derivable; decide +kernel)

theorem graphAtChecked1 : Every .empty (graphAt 1).read (graphType 1).read :=
  verified (t:=graphAt 1) (a:=graphType 1) 100 (by unfold derivable; decide +kernel)



def term (n : Nat) :=
  evaluate (evaluate (branch n).read (.two .app (introduction n).read (retractOp n)) (decoder n).read) (encoder n).read (start n).read
theorem smallProof : Every .empty (term 0) (conclusion 0).read :=
  (((branchChecked0.app (introductionChecked0.app contractSmall)).app TotalReflection.small).app encoderChecked0).app
    graphAtChecked0
theorem largeProof : Every .empty (term 1) (conclusion 1).read :=
  (((branchChecked1.app (introductionChecked1.app contractLarge)).app TotalReflection.large).app encoderChecked1).app
    graphAtChecked1
end TotalContraction
end RSTT.FlatParameters.Derivation
