import FlatParameters.Funext

/-! Sections with a prescribed value on a contractible base. The
computation is propositional and is proved by path induction. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script
def inverseTrans (i : Nat) (a p x y q u : Script) :=
  app (asT (elim i a x (lam a fun t => lam (path x t) fun _ =>
    arr (app p t) (app p x)) (idF (app p x)) y q)
    (arr (app p y) (app p x))) u

def thereBack (i : Nat) (a p x y q u : Script) :=
  let out := fun z r v => transport i a p x (inverseTrans i a p x z r v) z r
  let atZ := fun z r => piT (app p z) fun v => path (out z r v) v
  app (asT (elim i a x (lam a fun z => lam (path x z) (atZ z))
    (lam (app p x) refl) y q) (atZ y q)) u

def pointed (a p y u : Script) :=
  sig (piT a (app p)) fun s => path (app s y) u
def pointedType (i : Nat) := piT (U i) fun a =>
  arr (contr a) (piT (arr a (U i)) fun p => piT a fun y =>
    piT (app p y) (pointed a p y))

def sectionAt (i : Nat) := lam (U i) fun a => lam (contr a) fun c =>
  lam (arr a (U i)) fun p => lam a fun y => lam (app p y) fun u =>
  let x := fst c
  let h := snd c
  let v := inverseTrans i a p x y (app h y) u
  pair (pointed a p y u) (lam a fun z => transport i a p x v z (app h z))
    (thereBack i a p x y (app h y) u)

theorem sectionAtTyped :
    Every .empty (sectionAt 0).read (pointedType 0).read :=
  verified (t := sectionAt 0) (a := pointedType 0) 80 (by unfold derivable; decide +kernel)
end RSTT.FlatParameters.Derivation
