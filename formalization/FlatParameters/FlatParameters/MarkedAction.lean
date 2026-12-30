import FlatParameters.MarkedValues
import FlatParameters.AnchorMaps

/-! A marked diagram on a family of shapes yields a diagram in the anchored values by induction on the parameter path. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Marked
open Script Sorting Segment

def span (n : Nat) (a u b x : Script) := lam a (Limits.anchored n a u b x)

def marked (n : Nat) (a u b k t x i p : Script) := piT (app k i) fun w =>
  path (bin t i w) (app (Limits.points n a u b x i) p)
def lift (n : Nat) (a u b k l q t x r : Script) :=
  let m := lam a fun i => lam (path b i) (marked n a u b k t x i)
  let d := lam (app k b) fun w =>
    Vertical.move n (app u b) (bin t b (app l b)) (bin t b w) (ap (app t b) (app q w)) x r
  lam a fun i => lam (app k i) fun w =>
    pair (Limits.anchored n a u b x i) (bin t i w)
      (lam (path b i) fun p =>
        app (asT (elim n a b m d i p) (marked n a u b k t x i p)) w)

def liftType (n : Nat) := frame n piT fun a u b k _ _ _ x _ =>
  diagram a k (span n a u b x)
def liftTerm (n : Nat) := frame n lam (lift n)

theorem liftTermTyped : Every .empty (liftTerm 0).read (liftType 0).read :=
  verified (t := liftTerm 0) (a := liftType 0) 80 (by unfold derivable; decide +kernel)



end Marked
end RSTT.FlatParameters.Derivation
