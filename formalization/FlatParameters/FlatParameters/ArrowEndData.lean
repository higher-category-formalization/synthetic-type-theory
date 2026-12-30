import FlatParameters.ArrowSquare
import FlatParameters.VerticalResult

namespace RSTT.FlatParameters.Derivation.ArrowIdentity
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (specialize)
open RelativeGluing (glued)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000


def arrowTail (a : Form) := Form.sum (U 0) (arr a)
def arrowType := Form.sum (U 0) arrowTail
def record (a b f : Form) := pair arrowType a (pair (arrowTail a) b f)
def triangle (a f g h k : Form) := eq (lam a fun z => app k (app f z))
  (lam a fun z => app g (app h z))
def criterion := all (U 0) fun a => all (U 0) fun b => all (arr a b) fun f =>
  all (U 0) fun c => all (Form.sum (arr a c) (isEquiv a c)) fun h =>
  all (U 0) fun d => all (Form.sum (arr b d) (isEquiv b d)) fun k =>
  all (arr c d) fun g => arr (triangle a f g (fst h) (fst k)) (eq (record a b f) (record c d g))
theorem criterionChecked : Every .empty bySquare.read (criterion 0) := bySquareChecked

def inputs (k : Disjunction.Binder) (r : Form → Form → Form → Form) :=
  k (U 0) fun a => k (U 0) fun c => k (arr a c) (r a c)
def start (b a c h : Form) := glued a c h (eq b b)
def finish (b e a c h : Form) := glued a c h (eq e b)
def startEq (b : Form) := inputs all fun a c h =>
  Form.sum (arr (start b a c h) a) (isEquiv (start b a c h) a)
def finishEq (b e : Form) := inputs all fun a c h =>
  Form.sum (arr (finish b e a c h) c) (isEquiv (finish b e a c h) c)
def compare (b e l r : Form) := inputs all fun a c h =>
  let s := start b a c h
  let t := finish b e a c h
  all (arr s t) fun f => arr (triangle s f h (fst (three l a c h)) (fst (three r a c h)))
    (eq (record s t f) (record a c h))
def compareType := arr criterion (all (U 0) fun i => all i fun b => all i fun e =>
  all (startEq b) fun l => all (finishEq b e) fun r => compare b e l r)
def compareBody := lam criterion fun w => lam (U 0) fun i => lam i fun b => lam i fun e =>
  lam (startEq b) fun l => lam (finishEq b e) fun r => inputs lam fun a c h =>
    let s := start b a c h
    let t := finish b e a c h
    lam (arr s t) fun f => two (six w s t f a (three l a c h) c) (three r a c h) h
theorem compareBodyChecked : Every .empty (compareBody 0) (compareType 0) :=
  validate (by unfold accepts; decide +kernel)



end RSTT.FlatParameters.Derivation.ArrowIdentity
