import FlatParameters.EdgeFront
import FlatParameters.EdgeInnerApply
import FlatParameters.FixedHorn

/-! Compose the fixed-horn equivalence with the first-projection comparison. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition.Outer
open TT TT.Form TT.Induction Disjunction
open Promotion
open Promotion.Geometry (edges)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace Cocart
def rule (a s g k l f t r : Form) :=
  let b := edges s g k l
  let u := FixedHorn.source b t r f
  let p := FixedHorn.rho b t r f
  let q := front a s g k l f
  arr (FixedHorn.fixed b t r f)
    (isEquiv u (Form.fiber g l (app k f)) (compose u q p))

def universal := Front.args all fun a s g k l f =>
  all (U 0) fun t => all (arr t (edges s g k l)) (rule a s g k l f t)
def term := lam Inner.composeType fun mul => lam frontRule fun read =>
  Front.args lam fun a s g k l f =>
    lam (U 0) fun t => lam (arr t (edges s g k l)) fun r =>
      let b := edges s g k l
      let u := FixedHorn.source b t r f
      let v := FixedHorn.target b f
      let w := Form.fiber g l (app k f)
      let p := FixedHorn.rho b t r f
      let q := front a s g k l f
      six mul u v w p q (six read a s g k l f)

theorem checked : Every .empty (term 0) (arr Inner.composeType (arr frontRule universal) 0) :=
  validate (by unfold accepts; decide +kernel)
def op := evaluate (term 0) Inner.composeOp frontOp
theorem typed (Γ : Env) : Judges Γ op (universal 0) := by
  have p : Judges Γ (term 0) (arr Inner.composeType (arr frontRule universal) 0) :=
    checked.closed 0 Γ
  exact (p.app (Inner.composeTyped Γ)).app (frontTyped Γ)
end Cocart

end RSTT.FlatParameters.Derivation.EdgeComposition.Outer
