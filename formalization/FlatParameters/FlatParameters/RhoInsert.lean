import FlatParameters.TrianglePromotion

/-! Insert a point of an individual fiber into the corresponding fiber of the total map. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

def full (a p : Script) := sig a (app p)
def small (p k z : Script) := fiberT (app p (fst z)) (app k (fst z)) (snd z)
def large (a p q k z : Script) := fiberT (full a p) (totalAct a p q k) z
def params (n : Nat) (bind : Script → (Script → Script) → Script)
    (f : Script → Script → Script → Script → Script) :=
  bind (U n) fun a => bind (arr a (U 0)) fun p => bind (arr a (U 0)) fun q =>
  bind (eachMap a p q) (f a p q)
def atTarget (n : Nat) (bind : Script → (Script → Script) → Script)
    (f : Script → Script → Script → Script → Script → Script) :=
  params n bind fun a p q k => bind (full a q) (f a p q k)
def act (f a p q k z : Script) := app (bin (bin f a p) q k) z
def insert (n : Nat) := atTarget n lam fun a p q k z =>
  let t := full a q
  let m := lam t fun w => arr (small p k w) (large a p q k w)
  split z m (lam a fun x => lam (app q x) fun y =>
    let t' := pair t x y
    let i := lam (app q x) (pair t x)
    lam (fiberT (app p x) (app k x) y) fun h =>
      pair (large a p q k t') (pair (full a p) x (fst h)) (ap i (snd h)))
def insertType (n : Nat) := atTarget n piT fun a p q k z =>
  arr (small p k z) (large a p q k z)

theorem insertChecked0 : Every .empty (insert 0).read (insertType 0).read :=
  verified (t := insert 0) (a := insertType 0) 95 (by unfold derivable; decide +kernel)
theorem insertChecked1 : Every .empty (insert 1).read (insertType 1).read :=
  verified (t := insert 1) (a := insertType 1) 95 (by unfold derivable; decide +kernel)

end RSTT.FlatParameters.Derivation.Promotion.Rho
