import FlatParameters.RhoOuterFiber

/-! Preservation of the fixed edge, including arbitrary paths in the base horn and in the arrow type. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Outer

namespace Fibers
def edge (a c d r j : Script) := lam (plain a c d r) fun z => app j (fst (snd z))
def acts (a c d r h : Script) := lam (plain a c d r) fun z => app h (fst (snd z))
def labels (n : Nat) (bind : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script → Script → Script → Script → Script →
      Script → Script → Script → Script → Script → Script → Script) :=
  inputs n bind fun a b l c f e d r k =>
    bind (eqv a b f) fun j => bind (U n) fun y => bind (arr a y) fun u => bind (arr b y) fun v =>
      bind (Actual.commutes a f v u) fun h => bind y (body a b l c f e d r k j y u v h)
def fixed (n : Nat) := labels n piT fun a b l c f e d r k _ y u v h w =>
  Actual.fixed n (plain a c d r) (plain b c e r) y (transfer n a b l c f e d r k)
    (edge b c e r v) (edge a c d r u) (acts a c d r h) w
def mark (n : Nat) := lam (statement n) fun main => lam (Actual.inducedType n) fun carry =>
  labels n lam fun a b l c f e d r k j y u v h w =>
    let op := transfer n a b l c f e d r k
    let enlarged := bin (bin (bin (bin (bin main a b) l c) f e) d r) k j
    let test := act carry (plain a c d r) (plain b c e r) y op (edge b c e r v)
    app (bin (app test (edge a c d r u)) (acts a c d r h) w) enlarged
def markArgs (n : Nat) := arr (statement n) (arr (Actual.inducedType n) (fixed n))
theorem markChecked : Every .empty (mark 0).read (markArgs 0).read :=
  verified (t := mark 0) (a := markArgs 0) 125 (by unfold derivable; decide +kernel)
def marked (n : Nat) := evaluate (shift n (mark 0).read) (term n) (Actual.carry n)
theorem markedTyped0 (Γ : Env) : Judges Γ (marked 0) (fixed 0).read :=
  ((markChecked.closed 0 Γ).app (termTyped0 Γ)).app (Actual.carryReady0 Γ)
theorem markedTyped1 (Γ : Env) : Judges Γ (marked 1) (fixed 1).read :=
  ((markChecked.closed 1 Γ).app (termTyped1 Γ)).app (Actual.carryReady1 Γ)
end Fibers
end Outer
end RSTT.FlatParameters.Derivation.Promotion.Rho
