import FlatParameters.RhoInduced

/-! Precompose a fixed-edge restriction with an equivalence, allowing the first edge to agree only by a path. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Actual

def sourceData (n : Nat) (bind : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script → Script → Script → Script →
      Script → Script → Script) :=
  bind (U n) fun a => bind (U n) fun b => bind (U n) fun c => bind (U n) fun l =>
  bind (arr a b) fun f => bind (arr b c) fun g => bind (arr c l) fun e =>
  bind (arr a l) fun d => bind (commutes a (composite a f g) e d) fun k =>
  bind (arr l (U 0)) (body a b c l f g e d k)
def labelled (b c l g e w : Script) := piT l fun t => arr (app w t)
  (eqv (Vertical.along b c g (tag c e t)) (full c (tag c e t))
    (Vertical.project b c g (tag c e t)))
def witnessed (n : Nat) (a c l u e d k w : Script) := piT l fun t =>
  arr (app w t) (fixed n a c l u e d k t)
def beforeType (n : Nat) := sourceData n piT fun a b c l f g e d k w =>
  arr (eqv a b f) (arr (labelled b c l g e w)
    (witnessed n a c l (composite a f g) e d k w))
def beforeBody (n : Nat) := lam (inducedType n) fun lift => lam (chain n) fun compose =>
  sourceData n lam fun a b c l f g e d k w =>
  lam (eqv a b f) fun H => lam (labelled b c l g e w) fun E =>
  lam l fun t => lam (app w t) fun v =>
    let r := composite b g e
    let u := induced n a b l f r d k t
    let s := Vertical.project b c g (tag c e t)
    let first := app (bin (app (act lift a b l f r) d) k t) H
    chainAt compose (full a (tag a d t)) (full b (tag b r t)) (full c (tag c e t))
      u s first (bin E t v)
def beforeArgs (n : Nat) := arr (inducedType n) (arr (chain n) (beforeType n))
theorem beforeChecked0 : Every .empty (beforeBody 0).read (beforeArgs 0).read :=
  verified (t := beforeBody 0) (a := beforeArgs 0) 135 (by unfold derivable; decide +kernel)
theorem beforeChecked1 : Every .empty (beforeBody 1).read (beforeArgs 1).read :=
  verified (t := beforeBody 1) (a := beforeArgs 1) 135 (by unfold derivable; decide +kernel)
def before (n : Nat) := evaluate (beforeBody n).read (carry n) (composeEquiv n)
theorem beforeReady0 (Γ : Env) : Judges Γ (before 0) (beforeType 0).read :=
  ((beforeChecked0.closed 0 Γ).app (carryReady0 Γ)).app (composeTyped0 Γ)
theorem beforeReady1 (Γ : Env) : Judges Γ (before 1) (beforeType 1).read :=
  ((beforeChecked1.closed 0 Γ).app (carryReady1 Γ)).app (composeTyped1 Γ)
end Actual
end RSTT.FlatParameters.Derivation.Promotion.Rho
