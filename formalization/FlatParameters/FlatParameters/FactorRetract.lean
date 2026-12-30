import FlatParameters.FactorInduction

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Factor
open Script Sorting Selection

def retractBody (n : Nat) := lam (eliminateType n) fun e => lam (atSideType n) fun k =>
  entry n lam fun s a p q u w =>
    let m := lam (marked s p q) (goal s p q w)
    bin (bin (bin e s a) p q) m (bin (bin (bin k s a) p q) u w)
def retractArgs (n : Nat) := arr (eliminateType n) (arr (atSideType n) (retractType n))
theorem retractBodyTyped : Every .empty (retractBody 0).read (retractArgs 0).read :=
  verified (t := retractBody 0) (a := retractArgs 0) 80 (by unfold derivable; decide +kernel)



def retract := bin (retractBody 0) eliminate (atSide 0)
theorem retractTyped : Every .empty retract.read (retractType 0).read :=
  (retractBodyTyped.app eliminateTyped).app atSideTyped
end Factor
end RSTT.FlatParameters.Derivation
