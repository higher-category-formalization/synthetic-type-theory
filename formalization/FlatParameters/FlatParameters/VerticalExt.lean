import FlatParameters.VerticalLaw

/-! An equality of functions on the initial fiber, using the actual endpoint projections. -/
namespace RSTT.FlatParameters.Derivation.VerticalTransport
open TT TT.Form TT.Induction Disjunction
open GlueLift (atLines markMap mapType select pullBack)
open RelativeGluing (atEach graph product family glued)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000


def squareEqn (b e a c h s : Form) :=
  let init := glued a c h (eq b b)
  eq (lam init fun z => readAt b a c h (fst (app s z)) e)
    (lam init fun z => app h (begin b z))
def entry (b a c h t : Form) :=
  let k := app h t
  pair (glued a c h (eq b b)) k (const (eq b b) (pair (Form.fiber a h k) t (refl k)))
def transportMap (b e a c h s : Form) := lam a fun t =>
  readAt b a c h (fst (app s (entry b a c h t))) e
def direct (b e a c h s : Form) := eq (transportMap b e a c h s) h
def compare (b e a c h s : Form) := Form.prod (squareEqn b e a c h s) (direct b e a c h s)
def extType := inputs all fun _ b e _ a c h _ s _ => compare b e a c h s
def extBody := lam GluingHorn.fe fun fe => lam lineType fun prove =>
  inputs lam fun i b e m a c h stat s keep =>
    let init := glued a c h (eq b b)
    let p := lam init fun z => readAt b a c h (fst (app s z)) e
    let q := lam init fun z => app h (begin b z)
    let r := six (four prove i b e m) a c h stat s keep
    let v := five fe init (const init c) p q r
    let j := lam a fun t => app r (entry b a c h t)
    let u := five fe a (const a c) (transportMap b e a c h s) h j
    pair (compare b e a c h s) v u
def extArgs := arr GluingHorn.fe (arr lineType extType)
theorem extChecked : Every .empty (extBody 0) (extArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def extOp := evaluate (extBody 0) extProof.read (lineTerm 0)
theorem extReady : Every .empty extOp (extType 0) :=
  (extChecked.app GluingHorn.feTyped).app lineChecked

end RSTT.FlatParameters.Derivation.VerticalTransport
