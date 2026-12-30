import FlatParameters.MarkedPower
import FlatParameters.MarkedFiber

/-! The actual marked display of an arbitrary pair in a powered family,
as needed over a triangle in a glued family. -/
namespace RSTT.FlatParameters.Derivation.MarkDistribution
open TT TT.Form TT.Induction Disjunction Distribute
set_option maxRecDepth 33000
set_option maxHeartbeats 8200000

def powerTotal (q a d : Form) := Form.sum a fun x => arr q (app d x)
def field (w q a d z m : Form) := lifted w q a d (fst z) (snd z) (fst m) (snd m)
def display (w q a d z : Form) := Form.sum (mark w a (fst z)) (field w q a d z)
def displayRule := all (U 0) fun w => all (U 0) fun q => all (U 0) fun a =>
  all (arr a (U 0)) fun d => all (powerTotal q a d) fun z =>
    eq (mark w (powerTotal q a d) z) (display w q a d z)
def displayBody := lam Probes.Comparison.etaType fun eta => lam sumRule fun s =>
  lam powerRule fun p => lam (change Form.sum) fun vary =>
  lam (U 0) fun w => lam (U 0) fun q => lam (U 0) fun a =>
  lam (arr a (U 0)) fun d => lam (powerTotal q a d) fun z =>
    let t := powerTotal q a d
    let d' := functions q a d
    let x := fst z
    let y := snd z
    let l := mark w t z
    let u := original w a d' x y
    let v := dependent w a d' x y
    let r := display w q a d z
    let b := mark w a x
    let e := ap (lam t (mark w t)) (three eta a d' z)
    let h := four vary b (lam b fun m => under w a d' x y (fst m) (snd m))
      (lam b (field w q a d z)) (lam b fun m => two (six p w q a d x y) (fst m) (snd m))
    chain 1 (U 0) l u r (back 1 (U 0) u l e)
      (chain 1 (U 0) u v r (five s w a d' x y) h)
def displayArgs := arr Probes.Comparison.etaType
  (arr sumRule (arr powerRule (arr (change Form.sum) displayRule)))
theorem displayChecked : Every .empty (displayBody 0) (displayArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def displayOp := evaluate (evaluate (displayBody 0) Probes.Comparison.etaTerm.read sumOp) powerOp onSum
theorem displayTyped (Γ : Env) : Judges Γ displayOp (displayRule 0) := by
  have h : Judges Γ (.two .app (displayBody 0) Probes.Comparison.etaTerm.read)
      (arr sumRule (arr powerRule (arr (change Form.sum) displayRule)) 0) :=
    (displayChecked.app Probes.Comparison.etaTyped).closed 0 Γ
  exact ((h.app (sumTyped Γ)).app (powerTyped Γ)).app (Distribute.sumTyped Γ)

end RSTT.FlatParameters.Derivation.MarkDistribution
