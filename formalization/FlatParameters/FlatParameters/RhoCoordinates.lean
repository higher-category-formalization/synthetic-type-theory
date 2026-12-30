import FlatParameters.RhoJoin

/-! Currying sections on Δ² retains the dependence on the proof of the order relation. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Actual

def overS (s p : Script) := piT s (app p)
def atWitness (a m p i j : Script) := piT (rel m i j) fun r => app p (mk a m i j r)
def atSecond (a m p i : Script) := piT a (atWitness a m p i)
def curried (a m p : Script) := piT a (atSecond a m p)
def curryMap (a m p : Script) := lam (overS (triangle a m) p) fun h =>
  lam a fun i => lam a fun j => lam (rel m i j) fun r => app h (mk a m i j r)

def byParts (a m p g t : Script) :=
  let d := triangle a m
  split t p (lam a fun i => lam (Sorting.fiber a m i) fun w =>
    split w (lam (Sorting.fiber a m i) fun z => app p (pair d i z)) (app g i))
def uncurryMap (a m p : Script) := lam (curried a m p) fun g =>
  lam (triangle a m) (byParts a m p g)

def arg (bind : Script → (Script → Script) → Script)
    (f : Script → Script → Script → Script) :=
  bind (U 0) fun a => bind (op a) fun m => bind (arr (triangle a m) (U 0)) (f a m)
def backward := arg piT fun a m p => arr (curried a m p) (overS (triangle a m) p)
def extension := arg lam uncurryMap

def corners (a m p : Script) (bind : Script → (Script → Script) → Script)
    (f : Script → Script → Script → Script → Script) :=
  bind (curried a m p) fun g => bind a fun i => bind a fun j => bind (rel m i j) (f g i j)
def computation (back : Script) := arg piT fun a m p =>
  corners a m p piT fun g i j r =>
    path (app (bin (bin back a m) p g) (mk a m i j r)) (app (bin g i j) r)
def reflexive := arg piT fun a m p => corners a m p piT fun g i j r =>
  path (app (bin g i j) r) (app (bin g i j) r)
def reduced := arg lam fun a m p => corners a m p lam fun g i j r =>
  refl (app (bin g i j) r)
theorem extended : Every .empty extension.read backward.read :=
  verified (t := extension) (a := backward) 90 (by unfold derivable; decide +kernel)
theorem reflChecked : Every .empty reduced.read reflexive.read :=
  verified (t := reduced) (a := reflexive) 90 (by unfold derivable; decide +kernel)
def lawScope := Scope.empty.bind backward.read
def claim := computation (free 0) 1
theorem lawChecked : Every lawScope.env claim.raw (.univ 1) :=
  ((check (search 90) lawScope claim (.univ 1)).get (by decide +kernel)).down
theorem beta : Conv reflexive.read (computation extension).read :=
  ((conversion _ _ 95).get (by decide +kernel)).down
theorem betaChecked : Every .empty reduced.read (computation extension).read :=
  reflChecked.conv (instantiate (i:=1) lawChecked extended) beta

end Actual
end RSTT.FlatParameters.Derivation.Promotion.Rho
