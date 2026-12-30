import FlatParameters.SquareTransportEquation

/-! The diagonal transport is bottom transport followed by right transport for every square. -/
namespace RSTT.FlatParameters.Derivation.SquareTransport
open TT
open LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open Promotion.Squares (X A W Q context baseAt atFamily atChoices atPlane)
open Transpose (add)

namespace Open
theorem compute : Conv (derived 6) (formula (A 6) (W 6) (Q 6)) :=
  ((conversion _ _ 60).get (by decide +kernel)).down
theorem typed (Γ : Env) :
    Judges (context Γ 1) term (formula (A 6) (W 6) (Q 6)) :=
  (proofTyped Γ).conv (formulaTyped (atFamily Γ 1) (atChoices Γ 1) (atPlane Γ 1)) compute
end Open

variable {Γ : Env} {x a r v w q z u : Expr}
def args (x a r v w q : Expr) := add (Glue36.Applied.stage x a r v w) q
def witness (x a r v w q : Expr) := sub (args x a r v w q) Open.term
variable (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a (x.fn (.univ 0)))
    (hr : Judges Γ r (Categories.pointRezk x a)) (hv : Judges Γ v (Triangle.inner x a))
    (hw : Judges Γ w (Categories.coherent x a)) (hq : Judges Γ q x.power.power)

include hx ha hr hv hw hq
theorem assigned : SubOK (context .empty 1) Γ (args x a r v w q) := by
  unfold Promotion.Squares.context Promotion.Squares.stage Promotion.Squares.base
    args Glue36.Applied.stage Glue36.Applied.withInner Glue36.Applied.withRezk Glue36.Applied.family
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    change Judges Γ q (sub _ (Expr.var 4).power.power)
    simp only [Expr.power,sub_fn,sub]
    exact hq)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    change Judges Γ w (sub _ (Categories.coherent (.var 3) (.var 2)))
    rw [Glue36.Applied.subCoherent]
    exact hw)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    change Judges Γ v (sub _ (Triangle.inner (.var 2) (.var 1)))
    rw [Cocart.subInner]
    exact hv)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    change Judges Γ r (sub _ (Categories.pointRezk (.var 1) (.var 0)))
    rw [Cocart.subR]
    exact hr)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ ha
  refine @Transpose.extend _ _ _ _ .plain _ ?_ hx
  intro i t ρ h
  cases h.1

theorem transport : Judges Γ (witness x a r v w q) (formula a w q) := by
  have t := (Open.typed .empty).replace (assigned hx ha hr hv hw hq)
  rw [sub_formula] at t
  exact t
theorem atPoint (hz : Judges Γ z (corner a q start start)) :
    Judges Γ (.two .app (witness x a r v w q) z) (compare w q z) := by
  have t := (transport hx ha hr hv hw hq).app hz
  rw [← sub_replace,sub_compare,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk] at t
  exact t
omit hr hv in
theorem fromFour (hu : Judges Γ u (Categories.four x a)) :
    ∃ p, Judges Γ p (formula a w q) := by
  have d := Categories.tailTyped hu
  have inner := Triangle.promoteTyped hx ha (Categories.tailTyped d).fst
  exact ⟨_,transport hx ha d.fst inner hw hq⟩
end RSTT.FlatParameters.Derivation.SquareTransport
