import FlatParameters.AnchorLabels

namespace RSTT.FlatParameters.Derivation.AnchoredSections
open TT Script Sorting
set_option maxRecDepth 18000
set_option maxHeartbeats 4100000

/-! Comparing two markings over the same point compares their
dependent pairs. This step eliminates the second pair by Σ induction. -/

def atPair (t x p z : Script) :=
  let c := Limits.constrained t x p
  piT (Limits.equation x p (fst z)) fun q =>
    arr (path q (snd z)) (path (pair c (fst z) q) z)

def markPair (n : Nat) :=
  lam (U n) fun t => lam (U n) fun x => lam (arr x t) fun p =>
    let c := Limits.constrained t x p
    lam c fun z => split z (lam c (atPair t x p)) (lam t fun y =>
      let v := Limits.equation x p y
      lam v fun r => lam v fun q => lam (path q r) fun h =>
        ap (lam v (pair c y)) h)

def pairType (n : Nat) :=
  piT (U n) fun t => piT (U n) fun x => piT (arr x t) fun p =>
    piT (Limits.constrained t x p) (atPair t x p)

theorem pairChecked : Every .empty (markPair 0).read (pairType 0).read :=
  verified (t:=markPair 0) (a:=pairType 0) 90 (by unfold derivable; decide +kernel)

def repack (n : Nat) (a u b x s i : Script) :=
  pair (Limits.anchored n a u b x i) (fst (app s i)) (rebuilt n a u b x s i)

def pointTerm (n : Nat) :=
  lam (pairType n) fun k => lam (compareType n) fun comp =>
  withSection n lam fun a u b x s i =>
    let f := bin (bin k (app u i) (path b i)) (Limits.points n a u b x i) (app s i)
    bin f (rebuilt n a u b x s i) (bin (bin (bin comp a u) b x) s i)

def pointType (n : Nat) := withSection n piT fun a u b x s i =>
  path (repack n a u b x s i) (app s i)

def pointInputs (n : Nat) := arr (pairType n) (arr (compareType n) (pointType n))

theorem pointChecked : Every .empty (pointTerm 0).read (pointInputs 0).read :=
  verified (t:=pointTerm 0) (a:=pointInputs 0) 90 (by unfold derivable; decide +kernel)

def atPoints := bin (pointTerm 0) (markPair 0) labels
theorem atPointsReady : Every .empty atPoints.read (pointType 0).read :=
  (pointChecked.app pairChecked).app labelsReady

end RSTT.FlatParameters.Derivation.AnchoredSections
