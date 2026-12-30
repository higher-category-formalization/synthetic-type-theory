import FlatParameters.TotalMap

/-! To contract all fibers of a map it suffices to give centers
that agree with points of the graph. This argument only uses
the small source and target. -/
namespace RSTT.FlatParameters.Derivation.TotalReflection
open TT Script
set_option maxRecDepth 24000
set_option maxHeartbeats 5700000

def centers (a b f : Script) := piT b (fiberT a f)
def canonical (a f x : Script) := pair (fiberT a f (app f x)) x (refl (app f x))
def unitAt (a f c : Script) := piT a fun x => path (app c (app f x)) (canonical a f x)
def criterion := piT (U 0) fun a => piT (U 0) fun b => piT (arr a b) fun f =>
  piT (centers a b f) fun c => arr (unitAt a f c) (eqv a b f)
def byInduction := lam (U 0) fun a => lam (U 0) fun b => lam (arr a b) fun f =>
  lam (centers a b f) fun c => lam (unitAt a f c) fun u => lam b fun y =>
    let t := fiberT a f y
    let m := lam t fun z => path (app c y) z
    let step := lam a fun x => lam (path (app f x) y) fun p =>
      let motive := lam b fun v => lam (path (app f x) v) fun r =>
        path (app c v) (pair (fiberT a f v) x r)
      elim 0 b (app f x) motive (app u x) y p
    pair (contr t) (app c y) (lam t fun z => split z m step)
theorem criterionChecked : Every .empty byInduction.read criterion.read :=
  verified (t:=byInduction) (a:=criterion) 90 (by unfold derivable; decide +kernel)

def args (i : Nat) (bind : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script) :=
  bind (U i) fun x => bind (arr x (U 0)) fun a => bind (arr x (U 0)) fun b =>
  bind (eachMap x a b) (body x a b)
def total (x a : Script) := sig x (app a)
def premise (x a b f : Script) := eqv (total x a) (total x b) (totalAct x a b f)
def goal (i : Nat) := args i piT fun x a b f => arr (premise x a b f) (eachEquiv x a b f)

def display (a f z : Script) := fiberT (app a (fst z)) (app f (fst z)) (snd z)
def line (x a b f z : Script) := fiberT (total x a) (totalAct x a b f) z
def decode (x a b f z : Script) :=
  let u := total x b
  let k := totalAct x a b f
  lam (line x a b f z) fun p =>
    let v := fst p
    let m := lam u fun r => lam (path (app k v) r) fun _ => display a f r
    let l := canonical (app a (fst v)) (app f (fst v)) (snd v)
    elim 0 u (app k v) m l z (snd p)

def decodeType (i : Nat) := args i piT fun x a b f => piT (total x b) fun z =>
  arr (line x a b f z) (display a f z)
def decoder (i : Nat) := args i lam fun x a b f => lam (total x b) (decode x a b f)

theorem small : Every .empty (decoder 0).read (decodeType 0).read :=
  verified (t:=decoder 0) (a:=decodeType 0) 95 (by unfold derivable; decide +kernel)
theorem large : Every .empty (decoder 1).read (decodeType 1).read :=
  verified (t:=decoder 1) (a:=decodeType 1) 95 (by unfold derivable; decide +kernel)

end RSTT.FlatParameters.Derivation.TotalReflection
