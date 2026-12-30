import FlatParameters.RhoOrdinaryHorn

/-! An equivalence over the horn lifts to a comparison of homotopy pullbacks over every triangle. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Outer

namespace Fibers
def inputs (n : Nat) (bind : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  bind (U n) fun a => bind (U n) fun b => bind (U n) fun l => bind (U n) fun c =>
  bind (arr a b) fun f => bind (arr b l) fun e => bind (arr a l) fun d => bind (arr c l) fun r =>
    bind (Actual.commutes a f e d) (body a b l c f e d r)
def fiber (a c d r : Script) := lam c fun y => full a (tag a d (app r y))
def across (n : Nat) (a b l c f e d r k : Script) := lam c fun y =>
  Actual.induced n a b l f e d k (app r y)
def plain (a c d r : Script) := sig c fun y => sig a fun w => path (app d w) (app r y)
def transfer (n : Nat) (a b l c f e d r k : Script) :=
  lam (plain a c d r) fun z =>
    pair (plain b c e r) (fst z)
      (app (Actual.induced n a b l f e d k (app r (fst z))) (snd z))
def statement (n : Nat) := inputs n piT fun a b l c f e d r k =>
  arr (eqv a b f) (eqv (plain a c d r) (plain b c e r) (transfer n a b l c f e d r k))
def procedure (n : Nat) := lam (Actual.inducedType n) fun carry => lam (totalType n) fun total =>
  inputs n lam fun a b l c f e d r k => lam (eqv a b f) fun h =>
    let each := lam c fun y => app (bin (app (act carry a b l f e) d) k (app r y)) h
    act total c (fiber a c d r) (fiber b c e r) (across n a b l c f e d r k) each
def args (n : Nat) := arr (Actual.inducedType n) (arr (totalType n) (statement n))
theorem checked0 : Every .empty (procedure 0).read (args 0).read :=
  verified (t := procedure 0) (a := args 0) 115 (by unfold derivable; decide +kernel)
def term (n : Nat) := evaluate (shift n (procedure 0).read) (Actual.carry n) (totalProof n)
theorem termTyped0 (Γ : Env) : Judges Γ (term 0) (statement 0).read :=
  ((checked0.closed 0 Γ).app (Actual.carryReady0 Γ)).app (totalTyped Γ 0)
theorem termTyped1 (Γ : Env) : Judges Γ (term 1) (statement 1).read :=
  ((checked0.closed 1 Γ).app (Actual.carryReady1 Γ)).app (totalTyped Γ 1)
end Fibers
end Outer
end RSTT.FlatParameters.Derivation.Promotion.Rho
