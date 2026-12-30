import FlatParameters.ConstantEta
import FlatParameters.ConstantUse

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Constant
open Script Sorting Compose

def etaType (n : Nat) := header n piT fun a m Z b l d k _ =>
  piT (arr a Z) fun s =>
    arr (select a m Z b l d k s) (select a m Z b l d k (lam a (app s)))
def etaBody (n : Nat) := lam (localType n) fun H =>
  header n lam fun a m Z b l d k _ =>
    bin (bin (app H a) Z (evalSource a Z b)) (flatTriangle a m Z)
      (Constant.restriction a m Z b l d k)
def etaInputs (n : Nat) := arr (localType n) (etaType n)
theorem etaBodyTyped : Every .empty (etaBody 0).read (etaInputs 0).read :=
  verified (t := etaBody 0) (a := etaInputs 0) 80 (by unfold derivable; decide +kernel)

def toExpanded := app (etaBody 0) (localEta 0)
theorem toExpandedTyped : Every .empty toExpanded.read (etaType 0).read :=
  etaBodyTyped.app localEtaTyped
end Constant
end RSTT.FlatParameters.Derivation
