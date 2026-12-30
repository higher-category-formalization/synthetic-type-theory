import FlatParameters.Glue36Climb
import FlatParameters.GlueLiftSpecialize

/-! Lift the initial value whenever its height is identified with zero.
The inverse path is used to eliminate the height and the initial point
is retained in the resulting fiber. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap rows arrow slice)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 34000
set_option maxHeartbeats 6500000
set_option pp.maxSteps 650

namespace Initial
def gate (a b h : Form) := all b (Form.fiber a h)
def units (b a h : Form) := all (app a b) fun z => eq (two h b z) z
def heights (i b a : Form) := all i fun j => arr (app a b) (app a j)
def initial (i b a h : Form) := all i fun j => arr (eq j b)
  (gate (app a b) (app a j) (app h j))
def selectAt := all (U 0) fun i => all i fun b => all (arrow i) fun a =>
  all (heights i b a) fun h => arr (units b a h) (initial i b a h)
def choose := lam (U 0) fun i => lam i fun b => lam (arrow i) fun a =>
  lam (heights i b a) fun h => lam (units b a h) fun e =>
    let t := fun j => gate (app a b) (app a j) (app h j)
    let u := lam (app a b) fun y => pair (Form.fiber (app a b) (app h b) y) y (app e y)
    lam i fun j => lam (eq j b) fun p =>
      induction 0 i b (lam i fun k => lam (eq b k) fun _ => t k) u j (back 0 i j b p)

open GlueLift (marks)
def preimage (i f h p t : Form) :=
  Form.sum (rows i f) fun y => Form.prod (app p y) (eq (GlueLift.project i h y) t)
def take (i b f h p g r : Form) :=
  arr (GlueLift.select i b f p) (arr (GlueLift.unique i b g r)
    (arr (GlueLift.preserves i f h p r) (arr (gate (app f b) (app g b) (app h b))
      (all (rows i g) fun t => arr (app r t) (preimage i f h p t)))))
def rule := GlueLift.frames all fun i b f g h p r => take i b f h p g r
def run := GlueLift.frames lam fun i b f g h p r =>
  lam (GlueLift.select i b f p) fun s =>
  lam (GlueLift.unique i b g r) fun distinct =>
  lam (GlueLift.preserves i f h p r) fun keep =>
  lam (gate (app f b) (app g b) (app h b)) fun start =>
  lam (rows i g) fun t => lam (app r t) fun marked =>
    let z := app t b
    let u := app start z
    let lift := app s (fst u)
    let y := fst lift
    let py := snd (snd lift)
    let v := GlueLift.project i h y
    let pv := two keep y py
    let label := marks i b g r z
    let q := chain 0 (app g b) (app v b) (two h b (fst u)) z
      (ap (app h b) (fst (snd lift))) (snd u)
    let c := pair label v (pair (Form.prod (eq (app v b) z) (app r v)) q pv)
    let d := pair label t (pair (Form.prod (eq z z) (app r t)) (refl z) marked)
    let e := ap (lam label fst) (three distinct z c d)
    pair (preimage i f h p t) y (pair (Form.prod (app p y) (eq v t)) py e)

theorem choiceChecked : Every .empty (choose 0) (selectAt 0) :=
  validate (by unfold accepts; decide +kernel)
theorem runChecked : Every .empty (run 0) (rule 0) :=
  validate (by unfold accepts; decide +kernel)

end Initial
end RSTT.FlatParameters.Derivation.Glue36
