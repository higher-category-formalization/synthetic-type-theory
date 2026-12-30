import FlatParameters.FixedRestriction
import FlatParameters.SelectionTest

/-! Projection from boundaries with a marked first side. The initial path remains part of the mark comparison. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Factor
open Script Sorting Selection

def label (s p q : Script) := lam (boundary s p) fun z => app q (fst z)
def marked (s p q : Script) := Vertical.full (boundary s p) (label s p q)
def readDiag (s p q : Script) := lam (marked s p q) fun w => fst (snd (fst w))
def make (s p q g : Script) := lam (tagged s p q (app p g)) fun w =>
  pair (marked s p q) (sides s p (fst w) g (fst (snd w))) (snd (snd w))
def put (s p q w : Script) := lam s fun g => app (make s p q g) (app w (app p g))
def entry (n : Nat) (bind : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script → Script) :=
  bind (U n) fun s => bind (U n) fun a => bind (arr s a) fun p =>
  bind (arr s (U n)) fun q => bind (piT a fun x => isProp (tagged s p q x)) fun u =>
  bind (piT a (tagged s p q)) (k s a p q u)
def retractType (n : Nat) := entry n piT fun s _ p q _ w =>
  triangles (marked s p q) (put s p q w) (readDiag s p q)
def goal (s p q w z : Script) :=
  path (app (put s p q w) (app (readDiag s p q) z)) z
def partialGoal (s p q w y : Script) := piT (app q (fst y)) fun l =>
  goal s p q w (pair (marked s p q) y l)
def atSideType (n : Nat) := entry n piT fun s _ p q _ w =>
  piT s fun f => piT s fun g => piT (paths p f g) fun h =>
    partialGoal s p q w (sides s p f g h)
def atSide (n : Nat) := entry n lam fun s _ p q u w =>
  lam s fun f => lam s fun g => lam (paths p f g) fun h => lam (app q f) fun l =>
    let x := app p g
    ap (make s p q g) (bin (app u x) (app w x) (asTag s p q x f h l))
theorem atSideTyped : Every .empty (atSide 0).read (atSideType 0).read :=
  verified (t := atSide 0) (a := atSideType 0) 80 (by unfold derivable; decide +kernel)


end Factor
end RSTT.FlatParameters.Derivation
