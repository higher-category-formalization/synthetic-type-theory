import FlatParameters.TotalReflectionCenters

/-! Invertibility of a total map over the identity implies
invertibility of each component. The fibers are small, while the
base may lie in either of the first two universes. -/
namespace RSTT.FlatParameters.Derivation.TotalReflection
open TT TT.Form
set_option maxRecDepth 26000
set_option maxHeartbeats 4800000

def op (i : Nat) := Expr.two .app (proof i).read byInduction.read
def maps (x a b : Form) := all x fun j => arr (app a j) (app b j)
def action (x a b f : Form) := lam (Form.sum x (app a)) fun z =>
  pair (Form.sum x (app b)) (fst z) (app (app f (fst z)) (snd z))
def invertibleTotal (x a b f : Form) :=
  isEquiv (Form.sum x (app a)) (Form.sum x (app b)) (action x a b f)
def atPoint (a b f x : Form) := isEquiv (app a x) (app b x) (app f x)
def family (x : Form) (body : Form → Form → Form → Form) :=
  all (arr x (U 0)) fun a => all (arr x (U 0)) fun b => all (maps x a b) (body a b)
def rule (i : Nat) := all (U i) fun x => family x fun a b f =>
  arr (invertibleTotal x a b f) (all x (atPoint a b f))
theorem smallTyped (Γ : Env) : Judges Γ (op 0) (rule 0 0) :=
  (proofSmall.app criterionChecked).closed 0 Γ
theorem largeTyped (Γ : Env) : Judges Γ (op 1) (rule 1 0) :=
  (proofLarge.app criterionChecked).closed 0 Γ

end RSTT.FlatParameters.Derivation.TotalReflection
