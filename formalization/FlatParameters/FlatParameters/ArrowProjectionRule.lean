import FlatParameters.ArrowProjections

namespace RSTT.FlatParameters.Derivation.ArrowIdentity
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (specialize)
open RelativeGluing (glued)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000


def first (b a c h : Form) := lam (start b a c h) (VerticalTransport.begin b)
def second (b e a c h : Form) := lam (finish b e a c h) fst
def lower (b : Form) := inputs all fun a c h =>
  isEquiv (start b a c h) a (first b a c h)
def upper (b e : Form) := inputs all fun a c h =>
  isEquiv (finish b e a c h) c (second b e a c h)
def decoded (b e : Form) := inputs all fun a c h =>
  let s := start b a c h
  let t := finish b e a c h
  all (arr s t) fun f => arr (triangle s f h (first b a c h) (second b e a c h))
    (eq (record s t f) (record a c h))
def given := all (U 0) fun i => all i fun b => all i fun e =>
  arr (lower b) (arr (upper b e) (decoded b e))
def chooseType := arr compareType (arr criterion given)
def choose := lam compareType fun w => lam criterion fun k =>
  lam (U 0) fun i => lam i fun b => lam i fun e =>
  lam (lower b) fun p => lam (upper b e) fun q =>
    let l := inputs lam fun a c h =>
      let v := start b a c h
      pair (Form.sum (arr v a) (isEquiv v a)) (first b a c h) (three p a c h)
    let r := inputs lam fun a c h =>
      let v := finish b e a c h
      pair (Form.sum (arr v c) (isEquiv v c)) (second b e a c h) (three q a c h)
    six w k i b e l r

theorem chooseChecked : Every .empty (choose 0) (chooseType 0) :=
  validate (by unfold accepts; decide +kernel)



def tuned := evaluate (choose 0) (compareBody 0) bySquare.read
theorem tunedChecked : Every .empty tuned (given 0) :=
  (chooseChecked.app compareBodyChecked).app criterionChecked

end RSTT.FlatParameters.Derivation.ArrowIdentity
