import FlatParameters.TrianglePath
import FlatParameters.Contractions
import FlatParameters.Zip

/-! Full boundary paths enter the test for a local edge. Its witnesses
are unique before any hypothesis on the family or on the base. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

namespace Selection
open Script Sorting

def paths (p f g : Script) := path (app p f) (app p g)
def tail (s p f : Script) := sig s (paths p f)
def boundary (s p : Script) := sig s (tail s p)
def sides (s p f g u : Script) := pair (boundary s p) f (pair (tail s p f) g u)
def fills (s p t r f g u : Script) := fiberT t r (sides s p f g u)
def localAt (s p t r f : Script) := piT s fun g =>
  piT (paths p f g) fun u => contr (fills s p t r f g u)

def parameters (n : Nat) (bind : Script → (Script → Script) → Script)
    (b : Script → Script → Script → Script → Script → Script) :=
  bind (U n) fun s => bind (U n) fun a => bind (arr s a) fun p =>
    bind (U n) fun t => bind (arr t (boundary s p)) fun r => b s a p t r

def localType (n : Nat) := parameters n piT fun s _ p t r =>
  piT s fun f => isProp (localAt s p t r f)
def localBody (n : Nat) := lam (extType n) fun ext => lam (contractPropType n) fun cp =>
  parameters n lam fun s _ p t r =>
  lam s fun f => lam (localAt s p t r f) fun h => lam (localAt s p t r f) fun k =>
    let fiberAt := fun g u => contr (fills s p t r f g u)
    let compare := lam s fun g =>
      let d := bin ext (paths p f g) (lam (paths p f g) (fiberAt g))
      app (bin d (app h g) (app k g)) (lam (paths p f g) fun u =>
        bin (app cp (fills s p t r f g u)) (bin h g u) (bin k g u))
    let e := bin ext s (lam s fun g => piT (paths p f g) (fiberAt g))
    app (bin e h k) compare

def localInputs (n : Nat) := arr (extType n) (arr (contractPropType n) (localType n))
theorem localBodyTyped :
    Every .empty (localBody 0).read (localInputs 0).read :=
  verified (t := localBody 0) (a := localInputs 0) 80 (by unfold derivable; decide +kernel)

def localProof := bin (localBody 0) extProof contractProof
theorem localProofTyped : Every .empty localProof.read (localType 0).read :=
  (localBodyTyped.app funext).app contractTyped
end Selection
end RSTT.FlatParameters.Derivation
