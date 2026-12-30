import FlatParameters.Glue36Choose

open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT TT.Form TT.Induction Disjunction Glue36 Transport35.Product
open RelativeGluing (rows)
open Promotion.DiagramTest (P)
set_option maxRecDepth 34000
set_option maxHeartbeats 3000000

namespace InitialReplacement

def lift := all (arr I X) fun v => all (arr I I) fun k =>
  all (rows I (row X A v k)) fun t =>
    arr (two P (row X A v k) t) (arr (eq (app k lo) lo)
      (Form.sum (rows I (floor X A v lo)) fun y =>
        Form.prod (two P (floor X A v lo) y)
          (eq (pushUp I (lam X (climb X A W)) v k y) t)))

example (Γ : Env) : Judges (Transport35.Product.stage Γ 0)
    (Motion.replaceOp 0) (lift 5) :=
  Motion.replaceTyped Γ 0 (.inl rfl)

example (Γ : Env) : Judges (Transport35.Product.stage Γ 1)
    (Motion.replaceOp 1) (lift 5) :=
  Motion.replaceTyped Γ 1 (.inr rfl)

example (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) :
    Judges (Transport35.Product.stage Γ n) (sub Motion.atStage Open.baseOp)
      ((Categories.pointRezk (B 5) (A 5)).fn ((Triangle.inner (B 5) (A 5)).fn (baseLaw X A W 5))) :=
  Motion.mapStage Γ n hn (Open.baseTyped .empty n)

end InitialReplacement
