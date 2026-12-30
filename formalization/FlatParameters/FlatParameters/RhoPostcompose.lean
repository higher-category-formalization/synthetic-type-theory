import FlatParameters.RhoPreserves

/-! Compose on the target of a restriction while carrying both paths naming the fixed edge. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Pullback

def overArrows (n : Nat) (bind : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script → Script → Script → Script →
      Script → Script → Script → Script → Script) :=
  bind (U n) fun a => bind (U n) fun b => bind (U n) fun c => bind (U n) fun l =>
  bind (arr a b) fun r => bind (arr b c) fun g => bind (arr c l) fun e =>
  bind (arr b l) fun d => bind (arr a l) fun i => bind (Actual.commutes a r d i) fun p =>
  bind (Actual.commutes b g e d) fun q => bind (arr l (U 0)) (body a b c l r g e d i p q)

def inducedMap (n : Nat) (a b c l r g e d i p q t : Script) :=
  Actual.composite (full a (tag a i t)) (Actual.induced n a b l r d i p t) (Actual.induced n b c l g e d q t)
def composed (n : Nat) (a b c l r g e d i p q w : Script) :=
  piT l fun t => arr (app w t)
    (eqv (full a (tag a i t)) (full c (tag c e t)) (inducedMap n a b c l r g e d i p q t))
def postType (n : Nat) := overArrows n piT fun a b c l r g e d i p q w =>
  arr (eqv b c g) (arr (Actual.witnessed n a b l r d i p w) (composed n a b c l r g e d i p q w))
def post (n : Nat) := lam (Actual.inducedType n) fun H => lam (Actual.chain n) fun join =>
  overArrows n lam fun a b c l r g e d i p q w =>
    lam (eqv b c g) fun h => lam (Actual.witnessed n a b l r d i p w) fun k =>
    lam l fun t => lam (app w t) fun v =>
      let endpoints := bin (app (act H b c l g e) d) q t
      Actual.chainAt join (full a (tag a i t)) (full b (tag b d t)) (full c (tag c e t))
        (Actual.induced n a b l r d i p t) (Actual.induced n b c l g e d q t) (bin k t v) (app endpoints h)
def postArgs (n : Nat) := arr (Actual.inducedType n) (arr (Actual.chain n) (postType n))
theorem postChecked0 : Every .empty (post 0).read (postArgs 0).read :=
  verified (t := post 0) (a := postArgs 0) 120 (by unfold derivable; decide +kernel)
theorem postChecked1 : Every .empty (post 1).read (postArgs 1).read :=
  verified (t := post 1) (a := postArgs 1) 120 (by unfold derivable; decide +kernel)
def postProof (n : Nat) := evaluate (post n).read (Actual.carry n) (Actual.composeEquiv n)
theorem postReady0 (Γ : Env) : Judges Γ (postProof 0) (postType 0).read :=
  ((postChecked0.closed 0 Γ).app (Actual.carryReady0 Γ)).app (Actual.composeTyped0 Γ)
theorem postReady1 (Γ : Env) : Judges Γ (postProof 1) (postType 1).read :=
  ((postChecked1.closed 0 Γ).app (Actual.carryReady1 Γ)).app (Actual.composeTyped1 Γ)
end Pullback
end RSTT.FlatParameters.Derivation.Promotion.Rho
