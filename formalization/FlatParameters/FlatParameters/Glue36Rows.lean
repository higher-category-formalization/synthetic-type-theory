import FlatParameters.Glue36MarkRow
import FlatParameters.Glue36Replacement

/-! Pull all the vertical comparison data along the first coordinate of a line, and use the second coordinate for the two moving segments. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace Family
open Initial (line lower vertical)
def level (i x a b : Form) := lam x fun y => app a (pair (product x i) y b)
def send (i e x a : Form) := all x fun y => shiftType i e (vertical i x a y)
def agree (i b x a f g : Form) := all x fun y =>
  compatible b (vertical i x a y) (app f y) (app g y)
def through (i b x a f g r : Form) := all x fun y => all i fun j =>
  all (app (vertical i x a y) b) fun z => eq (two f y z) (three g y j (three r y j z))
def upper (i e m x a g : Form) :=
  all (arr i x) fun v => all (arr i i) fun k =>
    let d := line i x a v k
    all (rows i d) fun t => arr (two m d t) (two m (lower i e x a v) (pushUp i g v k t))
def test (i b e m x a f g c : Form) :=
  all (arr i x) fun v => all (arr i i) fun k =>
    let input := line i x a v k
    let bundle := RelativeGluing.family x i b (level i x a b) (level i x a e) f
    let output := line i x bundle v k
    let points := lam i fun j =>
      let y := app v j
      app (insert i b e (vertical i x a y) (app f y) (app g y) (app c y)) (app k j)
    GlueLift.preserves i input points (app m input) (app m output)
def data (n : Nat) (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k i fun e => k (Relative.isSet i) fun s =>
  k (GlueLift.mapType i) fun m => k (arr (U 0) (U 0)) fun h =>
  k (MarkedRows.marked i b m h) fun edge => k (U n) fun x =>
  k (arrow (product x i)) fun a => k (familyMap x (level i x a b) (level i x a e)) fun f =>
  k (send i e x a) fun g => k (agree i b x a f g) fun c =>
  k (Initial.family i b x a) (body i b e s m h edge x a f g c)
def inputs (i b e m h x a f g r : Form) (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form) :=
  k (RelativeGluing.atEach (product x i) h a) fun simple =>
  k (Initial.normal i b x a r) fun start =>
  k (through i b x a f g r) fun pass =>
  k (upper i e m x a g) fun top =>
  k (Initial.conclusion i b m x a r) (body simple start pass top)
def rule (n : Nat) := data n all fun i b e _ m h _ x a f g c r =>
  inputs i b e m h x a f g r all fun _ _ _ _ _ => test i b e m x a f g c
def proof (n : Nat) := lam MarkRow.rule fun z =>
  data n lam fun i b e s m h edge x a f g c r =>
  inputs i b e m h x a f g r lam fun simple start pass top bot =>
  lam (arr i x) fun v => lam (arr i i) fun k =>
    let d := line i x a v k
    lam (rows i d) fun t => lam (two m d t) fun w =>
      let overLine := lam i fun j => vertical i x a (app v j)
      let first := six z i b e s overLine (mapTo i f v)
      let second := six first (mapTo i g v) (mapTo i c v) (mapTo i r v)
        (mapTo i start v) (mapTo i pass v) k
      let inst := fun p => lam i fun j => app simple (pair (product x i) (app v j) p)
      let final := six second m h edge (inst b) (inst e) t
      two final (four top v k t w) (four bot v k t w)
def args (n : Nat) := arr MarkRow.rule (rule n)
theorem proofChecked0 : Every .empty (proof 0 0) (args 0 0) :=
  RowCheck.checked (by unfold RowCheck.valid; decide +kernel)
theorem proofChecked1 : Every .empty (proof 1 0) (args 1 0) :=
  RowCheck.checked (by unfold RowCheck.valid; decide +kernel)
def op (n : Nat) := Expr.two .app (proof n 0) MarkRow.op
theorem ready0 : Every .empty (op 0) (rule 0 0) := proofChecked0.app MarkRow.ready
theorem ready1 : Every .empty (op 1) (rule 1 0) := proofChecked1.app MarkRow.ready
end Family

end RSTT.FlatParameters.Derivation.Glue36
