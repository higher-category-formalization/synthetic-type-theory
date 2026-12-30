import FlatParameters.MarkedGateRows
import FlatParameters.MarkedTriangle

/-! A constant power preserves orthogonality whenever there is a
proof of the original test for each argument of the power. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows slice orth arrow atMaps ortho)
open GluingHorn (chosen fe qi)
set_option maxRecDepth 35000
set_option maxHeartbeats 8800000

def column (b d i : Form) := lam b fun x => two d x i
def power (b t d : Form) := lam b fun x => arr t (app d x)
def fixedArguments (k : Disjunction.Binder) (body : Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun a => k (U 0) fun b => k (arr a b) fun j =>
  k (U 0) fun t => k (arrow b) fun d => k (arr t (orth a b j d)) (body a b j t d)
def xRow (b t d : Form) := all b fun x => arr t (app d x)
def yRow (a j t d : Form) := all a fun x => arr t (app d (app j x))
def restrict (a b j t d : Form) := lam (xRow b t d) (slice a j)
def extend (a b j t d e : Form) := lam (yRow a j t d) fun y =>
  lam b fun x => lam t fun i => app (chosen (app e i) (column a y i)) x

def sectionType := fixedArguments all fun a b j t d e =>
  GluingHorn.triangles (xRow b t d) (extend a b j t d e) (restrict a b j t d)
def sectionBody := lam forward fun fw => lam fe fun ext => fixedArguments lam fun a b j t d e =>
  lam (xRow b t d) fun f =>
    let z := lam b fun x => lam t fun i => app (chosen (app e i) (lam a fun u => two f (app j u) i)) x
    let same := lam b fun x =>
      let h := lam t fun i => app (six fw a b j d (app e i) (column b f i)) x
      five ext t (const t (app d x)) (app z x) (app f x) h
    five ext b (power b t d) z f same
def retractType := fixedArguments all fun a b j t d e =>
  GluingHorn.triangles (yRow a j t d) (restrict a b j t d) (extend a b j t d e)
def retractBody := lam backward fun bw => lam fe fun ext => fixedArguments lam fun a b j t d e =>
  lam (yRow a j t d) fun f =>
    let z := lam a fun x => lam t fun i => app (chosen (app e i) (column a f i)) (app j x)
    let same := lam a fun x =>
      let h := lam t fun i => app (six bw a b j d (app e i) (column a f i)) x
      five ext t (const t (app d (app j x))) (app z x) (app f x) h
    five ext a (power a t (slice a j d)) z f same

def productBody := lam sectionType fun l => lam retractType fun r =>
  lam qi fun q => fixedArguments lam fun a b j t d e =>
    six q (xRow b t d) (yRow a j t d) (restrict a b j t d) (extend a b j t d e)
      (six l a b j t d e) (six r a b j t d e)
def productArgs := arr sectionType (arr retractType (arr qi (atMaps fixed)))

theorem sectionChecked : Every .empty (sectionBody 0) (arr forward (arr fe sectionType) 0) :=
  validate (by unfold accepts; decide +kernel)
theorem retractChecked : Every .empty (retractBody 0) (arr backward (arr fe retractType) 0) :=
  validate (by unfold accepts; decide +kernel)
theorem productChecked : Every .empty (productBody 0) (productArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def left := evaluate (sectionBody 0) (forthBody 0) extProof.read
def right := evaluate (retractBody 0) (backBody 0) extProof.read
def productOp := Expr.two .app (evaluate (productBody 0) left right) (qinvRule 0).read
theorem productTyped (Γ : Env) : Judges Γ productOp (atMaps fixed 0) := by
  have l := (sectionChecked.app forthChecked).app GluingHorn.feTyped
  have r := (retractChecked.app backChecked).app GluingHorn.feTyped
  have h : Judges Γ (evaluate (productBody 0) left right) (arr qi (atMaps fixed) 0) :=
    ((productChecked.app l).app r).closed 0 Γ
  exact h.app (qinv Γ 0)
end RSTT.FlatParameters.Derivation.MarkedRows
