import FlatParameters.ShortInd
import FlatParameters.RelativeGlueRows

/-! A path of two dependent sections from a homotopy of the first
components and paths over that homotopy for the second components.
The equality witnesses are retained by dependent homotopy induction. -/
namespace RSTT.FlatParameters.Derivation.Distribute
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows)
set_option maxRecDepth 26000
set_option maxHeartbeats 4300000

def params (k : Disjunction.Binder) (body : Form → Form → Form → Form) :=
  k (U 0) fun i => k (arr i (U 0)) fun a =>
  k (all i fun j => arr (app a j) (U 0)) (body i a)
def upper (i d f : Form) := all i fun j => two d j (app f j)
def divided (i a d : Form) := Form.sum (rows i a) (upper i d)
def send (i a d f g l u v : Form) := all i fun j =>
  eq (carry 0 (app a j) (app d j) (app f j) (app u j) (app g j) (app l j)) (app v j)
def under (i a d f g l : Form) :=
  let c := divided i a d
  all (upper i d f) fun u => all (upper i d g) fun v =>
  arr (send i a d f g l u v) (eq (pair c f u) (pair c g v))

def compare := params all fun i a d =>
  let r := rows i a
  all r fun f => all r fun g => all (Relative.links i f g) (under i a d f g)

def compareBody := lam ShortSeam.homInd fun ind => lam GluingHorn.fe fun ext =>
  params lam fun i a d =>
    let r := rows i a
    let m := lam r fun f => lam r fun g => lam (Relative.links i f g) (under i a d f g)
    let k := lam r fun f =>
      let c := divided i a d
      let b := upper i d f
      lam b fun u => lam b fun v => lam (Relative.links i u v) fun p =>
        let q := five ext i (lam i fun j => two d j (app f j)) u v p
        induction 0 b u (lam b fun w => lam (eq u w) fun _ =>
          eq (pair c f u) (pair c f w)) (refl (pair c f u)) v q
    four ind i a m k

def compareArgs := arr ShortSeam.homInd (arr GluingHorn.fe compare)

theorem compareChecked : Every .empty (compareBody 0) (compareArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def comparison := evaluate (compareBody 0) ShortSeam.op extProof.read
theorem ready : Every .empty comparison (compare 0) :=
  (compareChecked.app ShortSeam.ready).app GluingHorn.feTyped

end RSTT.FlatParameters.Derivation.Distribute
