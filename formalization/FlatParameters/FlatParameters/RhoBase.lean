import FlatParameters.RhoInsert

/-! At a reflexive target path, contraction in the smaller fiber contracts the canonical total point. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

def point (a p q k w : Script) :=
  let z := app (totalAct a p q k) w
  pair (large a p q k z) w (refl z)
def aim (f a p q k z v : Script) :=
  piT (contr (small p k z)) fun h => path (app (act f a p q k z) (fst h)) v
def caseAt (f a p q k w : Script) :=
  aim f a p q k (app (totalAct a p q k) w) (point a p q k w)

def normal (n : Nat) (f : Script) := params n piT fun a p q k =>
  piT a fun x => piT (app p x) fun y =>
    let w := pair (full a p) x y
    let z := app (totalAct a p q k) w
    let v := pair (small p k z) y (refl (snd z))
    path (app (act f a p q k z) v) (point a p q k w)
def baseType (n : Nat) (f : Script) := params n piT fun a p q k =>
  piT (full a p) (caseAt f a p q k)
def baseStep (n : Nat) := lam (insertType n) fun f => lam (normal n f) fun norm =>
  params n lam fun a p q k =>
  let t := full a p
  lam t fun w => split w (lam t (caseAt f a p q k)) (lam a fun x => lam (app p x) fun y =>
    let a' := pair t x y
    let z := app (totalAct a p q k) a'
    let v := pair (small p k z) y (refl (snd z))
    let g := act f a p q k z
    lam (contr (small p k z)) fun h =>
      joinPath n (large a p q k z) (app g (fst h)) (app g v) (point a p q k a')
        (ap g (app (snd h) v)) (bin (bin (bin norm a p) q k) x y))
def baseArgs (n : Nat) := piT (insertType n) fun f => arr (normal n f) (baseType n f)
def normalAt (n : Nat) := normal n (insert n)
def same (n : Nat) := params n lam fun a p q k =>
  lam a fun x => lam (app p x) fun y => refl (point a p q k (pair (full a p) x y))

def sameType (n : Nat) := params n piT fun a p q k =>
  piT a fun x => piT (app p x) fun y =>
    let v := point a p q k (pair (full a p) x y)
    path v v
def level (n : Nat) := U (n+1)

theorem baseChecked0 : Every .empty (baseStep 0).read (baseArgs 0).read :=
  verified (t := baseStep 0) (a := baseArgs 0) 95 (by unfold derivable; decide +kernel)
theorem baseChecked1 : Every .empty (baseStep 1).read (baseArgs 1).read :=
  verified (t := baseStep 1) (a := baseArgs 1) 95 (by unfold derivable; decide +kernel)
theorem normalChecked0 : Every .empty (same 0).read (sameType 0).read :=
  verified (t := same 0) (a := sameType 0) 95 (by unfold derivable; decide +kernel)
theorem normalChecked1 : Every .empty (same 1).read (sameType 1).read :=
  verified (t := same 1) (a := sameType 1) 95 (by unfold derivable; decide +kernel)

end RSTT.FlatParameters.Derivation.Promotion.Rho
