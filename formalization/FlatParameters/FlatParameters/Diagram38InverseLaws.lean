import FlatParameters.Diagram38Evaluation

/-! Contract just the extra coordinate, keeping the interval variable fixed. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Interval
open TT
open RelativeGluing (Product productTyped)
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000
variable {Γ : Env} {y f g a j : Expr}

namespace Core
open Script
def cylinder (x i : Script) := prod x i
def cylinderRule := piT (U 1) fun x => piT (U 0) fun i => piT x fun u =>
  arr (piT x (path u)) (piT (cylinder x i) fun z => path (pair (cylinder x i) u (snd z)) z)
def cylinderProof := lam (U 1) fun x => lam (U 0) fun i => lam x fun u =>
  lam (piT x (path u)) fun h =>
    let t := cylinder x i
    lam t fun z => split z (lam t fun w => path (pair t u (snd w)) w)
      (lam x fun v => lam i fun j => ap (lam x fun a => pair t a j) (app h v))

theorem checked : Every .empty cylinderProof.read cylinderRule.read :=
  verified (t:=cylinderProof) (a:=cylinderRule) 58 (by unfold derivable; decide +kernel)

end Core

def cylinderPath := FlatParameters.evaluate (FlatParameters.evaluate Core.cylinderProof.read X I)
  center walk
def retract (z : Expr) := Expr.pack (Product X) center (.one .snd z)
theorem cylinderPathTyped (Γ : Env) :
    Judges Γ cylinderPath (.bind .pi (Product X) (.two .ident (retract (.var 0)) (.var 0))) := by
  have h := ((RelativeGluing.specialize Core.checked Γ).app (xTyped Γ)).app (.basic .interval)
  exact (h.app (centerTyped Γ)).app (walkTyped Γ)

theorem retractAt {z : Expr} (hz : Judges Γ z (Product X)) :
    Judges Γ (.two .app cylinderPath z) (.two .ident (retract z) z) :=
  (cylinderPathTyped Γ).app hz

end RSTT.FlatParameters.Derivation.Diagram38.Interval
