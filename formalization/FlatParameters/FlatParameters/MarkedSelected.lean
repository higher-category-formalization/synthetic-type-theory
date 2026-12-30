import FlatParameters.MarkedLines

/-! If a selected marked edge has a property, every marked edge
does. Compare points in the marked fiber with their source paths. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open GlueLift (marks select unique)
open RelativeGluing (rows arrow)
set_option maxRecDepth 26000
set_option maxHeartbeats 6100000

def enhanced (i b a p r : Form) := all (app a b) fun x =>
  Form.sum (marks i b a p x) fun e => app r (fst e)
def variableFamily (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k (arrow i) fun a =>
  k (arr (rows i a) (U 0)) fun p => k (arr (rows i a) (U 0)) (body i b a p)
def chosenRule := variableFamily all fun i b a p r =>
  arr (enhanced i b a p r) (GlueLift.select i b a p)
def chosenBody := variableFamily lam fun i b a p r =>
  lam (enhanced i b a p r) fun v => lam (app a b) fun x => fst (app v x)
def arbitraryRule := variableFamily all fun i b a p r =>
  arr (enhanced i b a p r) (arr (unique i b a p) (all (rows i a) fun v =>
    arr (app p v) (app r v)))
def arbitraryBody := variableFamily lam fun i b a p r =>
  lam (enhanced i b a p r) fun s => lam (unique i b a p) fun un =>
  lam (rows i a) fun v => lam (app p v) fun e =>
    let x := app v b
    let w := app s x
    let m := marks i b a p x
    let u := pair m v (pair (Form.prod (eq x x) (app p v)) (refl x) e)
    let q := three un x (fst w) u
    carry 0 m (lam m fun z => app r (fst z)) (fst w) (snd w) u q
theorem chosenChecked : Every .empty (chosenBody 0) (chosenRule 0) :=
  validate (by unfold accepts; decide +kernel)
theorem arbitraryChecked : Every .empty (arbitraryBody 0) (arbitraryRule 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.MarkedRows
