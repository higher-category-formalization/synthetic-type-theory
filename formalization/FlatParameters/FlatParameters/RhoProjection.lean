import FlatParameters.RhoChain

/-! Evaluation of a Δ²-diagram into Σ X A, pointwise on its two projections. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Actual

def overShape (n : Nat) (bind : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script) :=
  bind (U 0) fun a => bind (op a) fun m => bind (U n) fun x =>
  bind (arr x (U 0)) (body a m x)

def rows (a m x p : Script) := lam (arr (triangle a m) x) fun f =>
  let d := lam a fun i => lam a fun j => lam (rel m i j) fun r => app p (app f (mk a m i j r))
  piT a fun i => piT a fun j => piT (rel m i j) fun r => app (bin d i j) r
def sumRows (a m x p : Script) := full (arr (triangle a m) x) (rows a m x p)
def projectMap (a m x p : Script) :=
  let s := triangle a m
  lam (diagram s x p) fun h =>
    pair (sumRows a m x p) (lam s fun t => fst (app h t))
      (lam a fun i => lam a fun j => lam (rel m i j) fun r => snd (app h (mk a m i j r)))

def splitType (n : Nat) := overShape n piT fun a m x p =>
  eqv (diagram (triangle a m) x p) (sumRows a m x p) (projectMap a m x p)
def splitBody (n : Nat) := lam (decompose n) fun dec => lam coordinates fun coords =>
  lam (alongAll n) fun total => lam (chain n) fun compose =>
  overShape n lam fun a m x p =>
    let s := triangle a m
    let d := arr s x
    let b := lam d (sec s p)
    let c := rows a m x p
    let fiber := fun f => lam s fun t => app p (app f t)
    let k := lam d fun f => curryMap a m (fiber f)
    let eq := lam d fun f => app (bin coords a m) (fiber f)
    let first := app (bin dec s x) p
    let second := act total d b c k eq
    let start := app (bin compose (diagram s x p) (full d b)) (full d c)
    bin (bin start (extract s x p) (totalAct d b c k)) first second
def splitArgs (n : Nat) := arr (decompose n) (arr coordinates
  (arr (alongAll n) (arr (chain n) (splitType n))))
theorem splitChecked0 : Every .empty (splitBody 0).read (splitArgs 0).read :=
  verified (t := splitBody 0) (a := splitArgs 0) 155 (by unfold derivable; decide +kernel)
theorem splitChecked1 : Every .empty (splitBody 1).read (splitArgs 1).read :=
  verified (t := splitBody 1) (a := splitArgs 1) 155 (by unfold derivable; decide +kernel)
def splitting (n : Nat) :=
  evaluate (evaluate (splitBody n).read (toPair n) coordsProof) (totalize n).read (composeEquiv n)
theorem splitReady0 (Γ : Env) : Judges Γ (splitting 0) (splitType 0).read :=
  ((((splitChecked0.closed 0 Γ).app (decomposeReady0 Γ)).app (coordinatesTyped Γ)).app
    (totalize0.closed 0 Γ)).app (composeTyped0 Γ)
theorem splitReady1 (Γ : Env) : Judges Γ (splitting 1) (splitType 1).read :=
  ((((splitChecked1.closed 0 Γ).app (decomposeReady1 Γ)).app (coordinatesTyped Γ)).app
    (totalize1.closed 0 Γ)).app (composeTyped1 Γ)
end Actual
end RSTT.FlatParameters.Derivation.Promotion.Rho
