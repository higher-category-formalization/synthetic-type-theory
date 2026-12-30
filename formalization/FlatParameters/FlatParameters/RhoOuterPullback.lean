import FlatParameters.RhoOuterAssignment

/-! Changing the horn presentation in the actual homotopy pullback over a fixed total arrow. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

open Squares (X A stage)
open Pullback.Standard (displayedTotal forget res forgetEdge target)
open Pullback.Standard.Variables (checkAfter)

def pull (a c d r : Form) := Form.sum c fun y => Form.fiber a d (app r y)
def labeled (a c d r j : Form) := lam (pull a c d r) fun z => app j (fst (snd z))
def transfer (n : Nat) (a b l c f e d r k : Form) :=
  lam (pull a c d r) fun z =>
    pair (pull b c e r) (fst z)
      (app (Literal.onPaths n a b l f e d k (app r (fst z))) (snd z))
def relative (n : Nat) (a b l c f e d r k y u v h : Form) :=
  let t := transfer n a b l c f e d r k
  let w := labeled a c d r u
  let z := labeled b c e r v
  let p := lam (pull a c d r) fun q => app h (fst (snd q))
  all y fun m => isEquiv (Literal.fixedAt (pull a c d r) w m)
    (Literal.fixedAt (pull b c e r) z m)
    (Literal.onPaths n (pull a c d r) (pull b c e r) y t z w p m)
def space := pull horns Family.triangles toBase res
def front := labeled horns Family.triangles toBase res label
def onPullback (n : Nat) (k : Form) :=
  transfer n horns displayedTotal Pullback.Standard.base Family.triangles (decomp n) forget toBase res k
def onFixed (n : Nat) (k h m : Form) :=
  Literal.onPaths n space Pullback.Standard.target Family.arrows (onPullback n k) Pullback.Standard.bottom
    front (lam space fun q => app h (fst (snd q))) m

namespace Parameters
def result (n : Nat) := relative n a b l c f e d r k y u v h
theorem instantiate (Γ : Env) (n : Nat)
    (hn : n = 0 ∨ n = 1)
    (s : SubOK (context n).env (stage Γ n) (args n)) :
    Judges (stage Γ n) (sub (args n) (compare 15)) (sub (args n) (result n 15)) :=
  checkAfter (u:=compare 15) (t:=result n 15) (context n) s (by rcases hn with rfl|rfl <;> decide +kernel)
end Parameters

def fixedTerm (n : Nat) := sub (Parameters.args n) (Parameters.compare 15)
def fixedType (n : Nat) := sub (Parameters.args n) (Parameters.result n 15)
theorem fixedTyped0 (Γ : Env) : Judges (stage Γ 0) (fixedTerm 0) (fixedType 0) :=
  Parameters.instantiate Γ 0 (.inl rfl) (Parameters.assignment Γ 0
    (Fibers.markedTyped0 _) (hornsTyped0 Γ) (Pullback.Standard.Variables.baseTyped0 Γ)
    (Pullback.Standard.Variables.displayTyped0 Γ) (decomposeTyped0 Γ) (projectionTyped0 Γ)
    (Pullback.Standard.Variables.resTyped0 Γ) (overTyped0 Γ) (decomposeEquiv0 Γ)
    (Pullback.Standard.forgetEdgeTyped Γ 0 (Pullback.Standard.Variables.baseTyped0 Γ)
      (Pullback.Standard.Variables.displayTyped0 Γ) (Pullback.Standard.Variables.sectionTyped0 Γ))
    (firstEdge0 Γ))
theorem fixedTyped1 (Γ : Env) : Judges (stage Γ 1) (fixedTerm 1) (fixedType 1) :=
  Parameters.instantiate Γ 1 (.inr rfl) (Parameters.assignment Γ 1
    (Fibers.markedTyped1 _) (hornsTyped1 Γ) (Pullback.Standard.Variables.baseTyped1 Γ)
    (Pullback.Standard.Variables.displayTyped1 Γ) (decomposeTyped1 Γ) (projectionTyped1 Γ)
    (Pullback.Standard.Variables.resTyped1 Γ) (overTyped1 Γ) (decomposeEquiv1 Γ)
    (Pullback.Standard.forgetEdgeTyped Γ 1 (Pullback.Standard.Variables.baseTyped1 Γ)
      (Pullback.Standard.Variables.displayTyped1 Γ) (Pullback.Standard.Variables.sectionTyped1 Γ))
    (firstEdge1 Γ))
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
