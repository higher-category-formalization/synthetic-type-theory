import FlatParameters.RhoReorder

/-! Dependent elimination of an ordered pair whose first entry itself has two components. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Outer
def byPair (a : Script) (p aim : Script → Script) (step : Script → Script → Script) :=
  let s := sig a p
  lam s fun z => split z (lam s aim) (lam a fun x => lam (p x) (step x))
def byNested (a : Script) (p q aim : Script → Script)
    (step : Script → Script → Script) :=
  let s := sig a p
  let d := sig s q
  lam d fun z => split z (lam d aim)
    (byPair a p (fun u => piT (q u) fun v => aim (pair d u v))
      (fun x y => step x y))

def nestedData (n : Nat) (bind : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script) :=
  bind (U n) fun a => bind (arr a (U 0)) fun p => bind (arr (full a p) (U n)) fun q =>
  bind (arr (full (full a p) q) (U n)) (body a p q)
def nestedCase (a p q c : Script) :=
  piT a fun x => piT (app p x) fun y =>
    let u := pair (full a p) x y
    piT (app q u) fun z => app c (pair (full (full a p) q) u z)
def nestedRule (n : Nat) := nestedData n piT fun a p q c => arr (nestedCase a p q c)
  (piT (full (full a p) q) (app c))
def nest (n : Nat) := nestedData n lam fun a p q c =>
  lam (nestedCase a p q c) fun e => byNested a (app p) (app q) (app c) (bin e)
theorem nestChecked0 : Every .empty (nest 0).read (nestedRule 0).read :=
  verified (t := nest 0) (a := nestedRule 0) 90 (by unfold derivable; decide +kernel)
theorem nestChecked1 : Every .empty (nest 1).read (nestedRule 1).read :=
  verified (t := nest 1) (a := nestedRule 1) 90 (by unfold derivable; decide +kernel)
end Outer
end RSTT.FlatParameters.Derivation.Promotion.Rho
