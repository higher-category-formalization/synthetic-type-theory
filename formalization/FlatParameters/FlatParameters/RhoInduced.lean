import FlatParameters.RhoPrepend

/-! The map over any fixed label induced by an equivalence and a commuting path. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Actual

def chainAt (v a b c f g h k : Script) := bin (bin (app (bin v a b) c) f g) h k
def commutes (a f e d : Script) := piT a fun x => path (app e (app f x)) (app d x)
def induced (n : Nat) (a b l f e d k t : Script) := lam (full a (tag a d t)) fun z =>
  pair (full b (tag b e t)) (app f (fst z))
    (app (pre n l (app e (app f (fst z))) (app d (fst z)) (app k (fst z)) t) (snd z))
def fixed (n : Nat) (a b l f e d k t : Script) :=
  eqv (full a (tag a d t)) (full b (tag b e t)) (induced n a b l f e d k t)
def overMaps (n : Nat) (bind : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  bind (U n) fun a => bind (U n) fun b => bind (U n) fun l =>
  bind (arr a b) fun f => bind (arr b l) fun e => bind (arr a l) fun d =>
  bind (commutes a f e d) fun k => bind l (body a b l f e d k)
def inducedType (n : Nat) := overMaps n piT fun a b l f e d k t =>
  arr (eqv a b f) (fixed n a b l f e d k t)
def inducedBody (n : Nat) := lam (preType n) fun transport =>
  lam (totalType n) fun total => lam (Vertical.liftType n) fun lift =>
  lam (chain n) fun compose =>
  overMaps n lam fun a b l f e d k t => lam (eqv a b f) fun H =>
    let r := tag b e t
    let p := tag a d t
    let q := lam a fun x => app r (app f x)
    let j := lam a fun x => pre n l (app e (app f x)) (app d x) (app k x) t
    let w := lam a fun x => act transport l (app e (app f x)) (app d x) (app k x) t
    let first := act total a p q j w
    let second := lam (full b r) fun z =>
      app (Vertical.act lift a b f r z) (app H (fst z))
    chainAt compose (full a p) (full a q) (full b r)
      (totalAct a p q j) (Vertical.project a b f r) first second
def inducedArgs (n : Nat) := arr (preType n) (arr (totalType n)
  (arr (Vertical.liftType n) (arr (chain n) (inducedType n))))
theorem inducedChecked : Every .empty (inducedBody 0).read (inducedArgs 0).read :=
  verified (t := inducedBody 0) (a := inducedArgs 0) 115 (by unfold derivable; decide +kernel)
def carry (n : Nat) :=
  evaluate (evaluate (shift n (inducedBody 0).read) (prepend n) (totalProof n))
    (shift n Vertical.liftProof.read) (composeEquiv n)
theorem carryReady0 (Γ : Env) : Judges Γ (carry 0) (inducedType 0).read :=
  ((((inducedChecked.closed 0 Γ).app (prependTyped0 Γ)).app
    (totalTyped Γ 0)).app (Vertical.liftTyped.closed 0 Γ)).app (composeTyped0 Γ)
theorem carryReady1 (Γ : Env) : Judges Γ (carry 1) (inducedType 1).read :=
  ((((inducedChecked.closed 1 Γ).app (prependTyped1 Γ)).app
    (totalTyped Γ 1)).app (Vertical.liftTyped.closed 1 Γ)).app (composeTyped1 Γ)
end Actual
end RSTT.FlatParameters.Derivation.Promotion.Rho
