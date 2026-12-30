import FlatParameters.TraceRead

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Trace
open Script Sorting Compose

def pre (a k r f : Script) := lam a fun i => lam (app k i) fun w => bin f i (bin r i w)
def fix (a k r : Script) := piT a fun i => piT (app k i) fun w => path (bin r i w) w
def param (n : Nat) (d : Script → (Script → Script) → Script)
    (z : Script → Script → Script → Script → Script → Script → Script) :=
  d (U n) fun a => d (arr a (U n)) fun k => d (arr a (U n)) fun p =>
  d (carrier a k k) fun r => d (fix a k r) fun h => d (carrier a k p) (z a k p r h)
def preType (n : Nat) := param n piT fun a k _ r _ f => path (pre a k r f) f
def preBody (n : Nat) := lam (extType n) fun ext =>
  param n lam fun a k p r h f =>
    let y := pre a k r f
    let z := lam a fun i => arr (app k i) (app p i)
    app (bin (bin ext a z) y f) (lam a fun i =>
      let c := app k i
      app (bin (bin ext c (lam c fun _ => app p i)) (app y i) (app f i))
        (lam c fun w => ap (app f i) (bin h i w)))
def preInputs (n : Nat) := arr (extType n) (preType n)
theorem preBodyTyped : Every .empty (preBody 0).read (preInputs 0).read :=
  verified (t := preBody 0) (a := preInputs 0) 80 (by unfold derivable; decide +kernel)


def preProof := app (preBody 0) extProof
theorem preTyped : Every .empty preProof.read (preType 0).read :=
  preBodyTyped.app funext
end Trace
end RSTT.FlatParameters.Derivation
