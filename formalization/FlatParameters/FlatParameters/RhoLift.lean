import FlatParameters.RhoPair

/-! Move the reflexive case along the full equality in the total target. No discreteness of the base is required. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

def pointStep (n : Nat) := lam (insertType n) fun f => lam (baseType n f) fun init =>
  atTarget n lam fun a p q k z =>
    let t := full a p
    let u := full a q
    let r := totalAct a p q k
    let b := large a p q k
    lam (b z) fun v => split v (lam (b z) (aim f a p q k z))
      (lam t fun w => lam (path (app r w) z) fun e =>
        elim n u (app r w) (lam u fun y => lam (path (app r w) y) fun d =>
          aim f a p q k y (pair (b y) w d)) (act init a p q k w) z e)
def pointType (n : Nat) (f : Script) := atTarget n piT fun a p q k z =>
  piT (large a p q k z) (aim f a p q k z)
def pointArgs (n : Nat) := piT (insertType n) fun f => arr (baseType n f) (pointType n f)
def lift (n : Nat) := lam (insertType n) fun f => lam (pointType n f) fun step =>
  atTarget n lam fun a p q k z =>
    let b := large a p q k z
    lam (contr (small p k z)) fun h =>
      pair (contr b) (app (act f a p q k z) (fst h))
        (lam b fun v => bin (act step a p q k z) v h)
def liftType (n : Nat) := atTarget n piT fun a p q k z =>
  arr (contr (small p k z)) (contr (large a p q k z))
def liftArgs (n : Nat) := piT (insertType n) fun f => arr (pointType n f) (liftType n)
theorem pointChecked0 : Every .empty (pointStep 0).read (pointArgs 0).read :=
  verified (t := pointStep 0) (a := pointArgs 0) 95 (by unfold derivable; decide +kernel)
theorem pointChecked1 : Every .empty (pointStep 1).read (pointArgs 1).read :=
  verified (t := pointStep 1) (a := pointArgs 1) 95 (by unfold derivable; decide +kernel)
theorem liftChecked0 : Every .empty (lift 0).read (liftArgs 0).read :=
  verified (t := lift 0) (a := liftArgs 0) 95 (by unfold derivable; decide +kernel)
theorem liftChecked1 : Every .empty (lift 1).read (liftArgs 1).read :=
  verified (t := lift 1) (a := liftArgs 1) 95 (by unfold derivable; decide +kernel)

def atPoint (n : Nat) := bin (pointStep n) (insert n) (base n)
def totalFiber (n : Nat) := bin (lift n) (insert n) (atPoint n)
theorem pointReady0 : Every .empty (atPoint 0).read (pointType 0 (insert 0)).read :=
  (pointChecked0.app insertChecked0).app baseReady0
theorem totalReady0 : Every .empty (totalFiber 0).read (liftType 0).read :=
  (liftChecked0.app insertChecked0).app pointReady0
theorem pointReady1 : Every .empty (atPoint 1).read (pointType 1 (insert 1)).read :=
  (pointChecked1.app insertChecked1).app baseReady1
theorem totalReady1 : Every .empty (totalFiber 1).read (liftType 1).read :=
  (liftChecked1.app insertChecked1).app pointReady1

end RSTT.FlatParameters.Derivation.Promotion.Rho
