import FlatParameters.PowerEta

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace PowerSplit
open Script
open SmallPower (apply5 call)

def leftType (n : Nat) := enter n piT fun i x a =>
  triangles (arr i (full x a)) (combine i x a) (unpack i x a)
def leftArgs (n : Nat) := arr (extTypeAt 0 n) (leftType n)
def left (n : Nat) := lam (extTypeAt 0 n) fun ext => enter n lam fun i x a =>
  let t := full x a
  let m := lam t fun z => path (pair t (fst z) (snd z)) z
  let l := lam x fun v => lam (app a v) fun u => refl (pair t v u)
  lam (arr i t) fun v =>
    let z := lam i fun j => pair t (fst (app v j)) (snd (app v j))
    apply5 ext i (lam i fun _ => t) z v (lam i fun j => split (app v j) m l)
def rightType (n : Nat) := enter n piT fun i x a =>
  triangles (packed i x a) (unpack i x a) (combine i x a)
def rightArgs (n : Nat) := arr (etaType n) (rightType n)
def right (n : Nat) := lam (etaType n) fun law => enter n lam fun i x a =>
  let t := packed i x a
  let m := lam t fun z => path (app (unpack i x a) (app (combine i x a) z)) z
  lam t fun z => split z m (app (call law i x) a)
theorem leftChecked0 : Every .empty (left 0).read (leftArgs 0).read :=
  verified (t:=left 0) (a:=leftArgs 0) 100 (by unfold derivable; decide +kernel)

theorem leftChecked1 : Every .empty (left 1).read (leftArgs 1).read :=
  verified (t:=left 1) (a:=leftArgs 1) 100 (by unfold derivable; decide +kernel)

theorem rightChecked0 : Every .empty (right 0).read (rightArgs 0).read :=
  verified (t:=right 0) (a:=rightArgs 0) 100 (by unfold derivable; decide +kernel)

theorem rightChecked1 : Every .empty (right 1).read (rightArgs 1).read :=
  verified (t:=right 1) (a:=rightArgs 1) 100 (by unfold derivable; decide +kernel)



end PowerSplit
end RSTT.FlatParameters.Derivation
