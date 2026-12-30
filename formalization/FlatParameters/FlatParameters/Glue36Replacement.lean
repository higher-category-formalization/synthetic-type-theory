import FlatParameters.Glue36Initial
import FlatParameters.Glue36AtStage

/-! Replacement over a product line with identified initial height.
Choose the source of the lift using the endpoint comparison.
Preservation and uniqueness then determine the full section. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap rows arrow slice)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 34000
set_option maxHeartbeats 6500000
set_option pp.maxSteps 650

namespace Initial
def line (i x a v k : Form) :=
  lam i fun j => app a (pair (product x i) (app v j) (app k j))
def lower (i b x a v : Form) :=
  lam i fun j => app a (pair (product x i) (app v j) b)
def vertical (i x a u : Form) :=
  lam i fun j => app a (pair (product x i) u j)
def family (i b x a : Form) := all x fun u => heights i b (vertical i x a u)
def normal (i b x a h : Form) := all x fun u => units b (vertical i x a u) (app h u)
def restrict (i h v k : Form) := lam i fun j => two h (app v j) (app k j)
def preserve (i b m x a h : Form) :=
  all (arr i x) fun v => all (arr i i) fun k =>
    let f := lower i b x a v
    let g := line i x a v k
    all (rows i f) fun y => arr (two m f y) (two m g (pushUp i h v k y))
def conclusion (i b m x a h : Form) :=
  all (arr i x) fun v => all (arr i i) fun k =>
    let f := lower i b x a v
    let g := line i x a v k
    all (rows i g) fun t => arr (two m g t) (arr (eq (app k b) b)
      (Form.sum (rows i f) fun y => Form.prod (two m f y) (eq (pushUp i h v k y) t)))
def requests (i o x a : Form) := all (arr i (product x i)) fun z => app o (mapTo i a z)
def data (n : Nat) (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k (GlueLift.mapType i) fun m => k (GlueLift.pred i) fun o =>
  k (GlueLift.identify i b m o) fun un => k (U n) fun x => k (arrow (product x i)) fun a =>
  k (family i b x a) fun h => k (Surface.lifts i b m (product x i) a) fun s =>
  k (requests i o x a) fun q => k (preserve i b m x a h) fun p =>
  k (normal i b x a h) (body i b m o un x a h s q p)
def result (n : Nat) := data n all fun i b m _ _ x a h _ _ _ _ => conclusion i b m x a h
def lift (n : Nat) := lam selectAt fun source => lam rule fun solver =>
  data n lam fun i b m _ un x a h s q p unit =>
  lam (arr i x) fun v => lam (arr i i) fun k =>
    let f := lower i b x a v
    let g := line i x a v k
    let u := restrict i h v k
    let l := lam i fun j => pair (product x i) (app v j) b
    let r := lam i fun j => pair (product x i) (app v j) (app k j)
    let d := app v b
    let w := vertical i x a d
    let c := five source i b w (app h d) (app unit d)
    let z := two un g (app q r)
    let solve := four (six solver i b f g u (app m f)) (app m g) (app s l) z (two p v k)
    lam (rows i g) fun t => lam (two m g t) fun marked =>
    lam (eq (app k b) b) fun path => three solve (two c (app k b) path) t marked
def arguments (n : Nat) := arr selectAt (arr rule (result n))

theorem checked0 : Every .empty (lift 0 0) (arguments 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem checked1 : Every .empty (lift 1 0) (arguments 1 0) :=
  validate (by unfold accepts; decide +kernel)
def term (n : Nat) := evaluate (lift n 0) (choose 0) (run 0)
theorem ready0 : Every .empty (term 0) (result 0 0) :=
  (checked0.app choiceChecked).app runChecked
theorem ready1 : Every .empty (term 1) (result 1 0) :=
  (checked1.app choiceChecked).app runChecked

end Initial
end RSTT.FlatParameters.Derivation.Glue36
