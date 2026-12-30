import FlatParameters.FactorCompose

/-! Cancel an invertible map after the map being tested. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Factor.Start
open Script Sorting Selection

open Limits
def inj (y g : Script) := piT y fun a => piT y fun b =>
  arr (path (app g a) (app g b)) (path a b)
def injType (n : Nat) := piT (U n) fun y => piT (U n) fun z =>
  piT (arr y z) fun g => arr (eqv y z g) (inj y g)
def injBody (n : Nat) := lam (U n) fun y => lam (U n) fun z =>
  lam (arr y z) fun g => lam (eqv y z g) fun e =>
  lam y fun a => lam y fun b => lam (path (app g a) (app g b)) fun h =>
    let x := inverse e (app g a)
    let w := inverse e (app g b)
    let p := reversePath n y x a (Limits.unit y g e a)
    let m := ap (lam z (inverse e)) h
    joinPath n y a x b p (joinPath n y x w b m (Limits.unit y g e b))
theorem injBodyTyped : Every .empty (injBody 0).read (injType 0).read :=
  verified (t := injBody 0) (a := injType 0) 80 (by unfold derivable; decide +kernel)


def chainData (n : Nat) (b : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script → Script → Script) :=
  b (U n) fun x => b (U n) fun y => b (U n) fun z =>
  b (arr x y) fun f => b (arr y z) fun g =>
  b (eqv y z g) fun e => b (eqv x z (twice x f g)) (k x y z f g e)
def dropType (n : Nat) := chainData n piT fun x y _ f _ _ _ => eqv x y f
def dropBody (n : Nat) := lam (injType n) fun inject => lam (qinvType n) fun q =>
  chainData n lam fun x y z f g e d =>
    let r := lam y fun t => inverse d (app g t)
    let l := lam x (Limits.unit x (twice x f g) d)
    let j := lam y fun t =>
      let a := app f (app r t)
      app (bin (bin (bin inject y z) g e) a t) (counit d (app g t))
    bin (bin (bin q x y) f r) l j
def dropArgs (n : Nat) := arr (injType n) (arr (qinvType n) (dropType n))
theorem dropBodyTyped : Every .empty (dropBody 0).read (dropArgs 0).read :=
  verified (t := dropBody 0) (a := dropArgs 0) 80 (by unfold derivable; decide +kernel)


def applyDrop := app (dropBody 0) (injBody 0)
def drop := Expr.two .app (shift 0 applyDrop.read) (qinvRule 0).read
theorem dropTyped (Γ : Env) : Judges Γ drop (dropType 0).read := by
  have k : Judges Γ (shift 0 applyDrop.read)
      ((qinvType 0).read.fn (dropType 0).read) := (dropBodyTyped.app injBodyTyped).closed 0 Γ
  exact k.applyFn (qinv Γ 0)
end Factor.Start
end RSTT.FlatParameters.Derivation
