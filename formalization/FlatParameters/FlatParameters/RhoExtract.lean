import FlatParameters.GlobalExt
import FlatParameters.Reassemble
import FlatParameters.RhoRestriction

/-! Split a map into the total space into the underlying diagram and a section with small fibers. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Actual

def dataAt (n : Nat) (k : Script → (Script → Script) → Script)
    (args : Script → Script → Script → Script) :=
  k (U 0) fun s => k (U n) fun x => k (arr x (U 0)) (args s x)
def sec (s a f : Script) := piT s fun t => app a (app f t)
def diagram (s x a : Script) := arr s (full x a)
def displayed (s x a : Script) := sig (arr s x) (sec s a)
def extract (s x a : Script) := lam (diagram s x a) fun h =>
  pair (displayed s x a) (lam s fun t => fst (app h t)) (lam s fun t => snd (app h t))
def join (s x a : Script) := lam (displayed s x a) fun z =>
  lam s fun t => pair (full x a) (app (fst z) t) (app (snd z) t)
def left (n : Nat) := dataAt n piT fun s x a =>
  triangles (diagram s x a) (join s x a) (extract s x a)
def right (n : Nat) := dataAt n piT fun s x a =>
  triangles (displayed s x a) (extract s x a) (join s x a)
def decompose (n : Nat) := dataAt n piT fun s x a =>
  eqv (diagram s x a) (displayed s x a) (extract s x a)
def retractBody (n : Nat) := lam (extTypeAt 0 n) fun ext =>
  dataAt n lam fun s x a =>
  let d := full x a
  lam (diagram s x a) fun h =>
    let h' := app (join s x a) (app (extract s x a) h)
    let p := lam s fun t => split (app h t) (lam d fun z => path (pair d (fst z) (snd z)) z)
      (lam x fun i => lam (app a i) fun j => refl (pair d i j))
    app (bin (bin ext s (lam s fun _ => d)) h' h) p
def retractType (n : Nat) := arr (extTypeAt 0 n) (left n)
theorem retractChecked0 : Every .empty (retractBody 0).read (retractType 0).read :=
  verified (t := retractBody 0) (a := retractType 0) 95 (by unfold derivable; decide +kernel)
theorem retractChecked1 : Every .empty (retractBody 1).read (retractType 1).read :=
  verified (t := retractBody 1) (a := retractType 1) 95 (by unfold derivable; decide +kernel)
def transportType (n : Nat) := piT (U n) fun d => piT (U 0) fun b =>
  piT (arr d (arr b (U 0))) fun p => piT d fun x => piT d fun y =>
  arr (path x y) (piT (displayFn b p y) (liftResult d b p x y))

def transportBody (n : Nat) := lam (U n) fun d => lam (U 0) fun b =>
  lam (arr d (arr b (U 0))) fun p => lam d fun x => lam d fun y =>
  lam (path x y) fun q =>
  let z := sig d (displayFn b p)
  let k := displayFn b p x
  let m := lam d fun t => lam (path x t) fun _ =>
    piT (displayFn b p t) (liftResult d b p x t)
  let base := lam k fun h =>
    pair (liftResult d b p x x h) h (ap (lam k (pair z x)) (eta h))
  elim n d x m base y q

theorem transportChecked0 : Every .empty (transportBody 0).read (transportType 0).read :=
  verified (t := transportBody 0) (a := transportType 0) 95 (by unfold derivable; decide +kernel)
theorem transportChecked1 : Every .empty (transportBody 1).read (transportType 1).read :=
  verified (t := transportBody 1) (a := transportType 1) 95 (by unfold derivable; decide +kernel)
end Actual
end RSTT.FlatParameters.Derivation.Promotion.Rho
