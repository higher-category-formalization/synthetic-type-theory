import FlatParameters.SortedTriangle

/-! Paths in a principal downset and a specified contraction of the downset at zero. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Segment
open Script Sorting

def pt (a m i j p : Script) := pair (Sorting.fiber a m i) j p
def pathType (n : Nat) := piT (U n) fun a => piT (op a) fun m => arr (unique a m)
  (piT a fun i => piT a fun j => piT (rel m i j) fun p =>
    piT a fun k => arr (path j k) (piT (rel m i k) fun q =>
      path (pt a m i j p) (pt a m i k q)))

def compare (n : Nat) := lam (U n) fun a => lam (op a) fun m =>
  lam (unique a m) fun u => lam a fun i => lam a fun j => lam (rel m i j) fun p =>
  lam a fun k => lam (path j k) fun l =>
    let motive := lam a fun z => lam (path j z) fun _ => piT (rel m i z) fun q =>
      path (pt a m i j p) (pt a m i z q)
    let without := lam (rel m i j) fun q =>
      ap (lam (rel m i j) (pt a m i j)) (bin (bin u j i) p q)
    elim n a j motive without k l

def lower (a m b : Script) := piT a fun i => rel m i b
def upper (a m e : Script) := piT a (rel m e)
def idem (a m : Script) := piT a fun i => rel m i i

def equalBottomType (n : Nat) := piT (U n) fun a => piT (op a) fun m =>
  piT a fun b => arr (comm a m) (arr (lower a m b)
    (piT a fun j => arr (rel m b j) (path b j)))
def equalBottom (n : Nat) := lam (U n) fun a => lam (op a) fun m =>
  lam a fun b => lam (comm a m) fun c => lam (lower a m b) fun l =>
  lam a fun j => lam (rel m b j) fun p =>
    let q := joinPath n a (bin m b j) (bin m j b) j (bin c b j) p
    joinPath n a b (bin m b j) j (reversePath n a (bin m b j) b (app l j)) q

def bottomType (n : Nat) := piT (U n) fun a => piT (op a) fun m => piT a fun b =>
  arr (unique a m) (arr (comm a m) (piT (lower a m b) fun l =>
    piT (Sorting.fiber a m b) (path (pt a m b b (app l b)))))
def bottomBody (n : Nat) := lam (pathType n) fun k => lam (equalBottomType n) fun w =>
  lam (U n) fun a => lam (op a) fun m => lam a fun b => lam (unique a m) fun u =>
  lam (comm a m) fun c => lam (lower a m b) fun l =>
    let d := Sorting.fiber a m b
    let v := pt a m b b (app l b)
    lam d fun y => split y (lam d (path v)) (lam a fun j => lam (rel m b j) fun p =>
      let q := app (bin (bin (bin w a m) b c) l j) p
      app (bin (bin (bin (bin k a m) u b) b (app l b)) j q) p)
def bottomInputs (n : Nat) := arr (pathType n) (arr (equalBottomType n) (bottomType n))

theorem compareTyped : Every .empty (compare 0).read (pathType 0).read :=
  verified (t := compare 0) (a := pathType 0) 80 (by unfold derivable; decide +kernel)

theorem equalBottomTyped : Every .empty (equalBottom 0).read (equalBottomType 0).read :=
  verified (t := equalBottom 0) (a := equalBottomType 0) 80 (by unfold derivable; decide +kernel)

theorem bottomBodyTyped : Every .empty (bottomBody 0).read (bottomInputs 0).read :=
  verified (t := bottomBody 0) (a := bottomInputs 0) 80 (by unfold derivable; decide +kernel)


def bottom := bin (bottomBody 0) (compare 0) (equalBottom 0)
theorem bottomTyped : Every .empty bottom.read (bottomType 0).read :=
  (bottomBodyTyped.app compareTyped).app equalBottomTyped

end Segment
end RSTT.FlatParameters.Derivation
