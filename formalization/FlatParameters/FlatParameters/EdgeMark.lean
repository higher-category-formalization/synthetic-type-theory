import FlatParameters.MarkedPair
import FlatParameters.MarkedFixed

/-! Mark a point by a family of paths to an endpoint. A path to the
endpoint that agrees with all the markings lifts with a specified
first projection. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

def origin (w a x : Form) := pair (mark w a x) x (const w (refl x))
def project (w a x : Form) := lam (mark w a x) fst
def based (w a y x p h : Form) :=
  Form.sum (eq (pair (mark w a x) y h) (origin w a x)) fun s =>
    eq (ap (project w a x) s) p

def constantPath := all (U 0) fun w => all (U 0) fun a => all a fun y =>
  all a fun x => all (eq y x) fun p => based w a y x p (const w p)
def pathBody := lam (U 0) fun w => lam (U 0) fun a => lam a fun y =>
  lam a fun x => lam (eq y x) fun p =>
    let m := lam a fun z => lam (eq y z) fun q => based w a y z q (const w q)
    let c := pair (based w a y y (refl y) (const w (refl y)))
      (refl (origin w a y)) (refl (refl y))
    induction 0 a y m c x p

def liftPath := all (U 0) fun w => all (U 0) fun a => all a fun y =>
  all a fun x => all (eq y x) fun p => all (arr w (eq y x)) fun h =>
  arr (all w fun i => eq p (app h i)) (based w a y x p h)
def liftBody := lam GluingHorn.fe fun ext => lam constantPath fun start =>
  lam (U 0) fun w => lam (U 0) fun a => lam a fun y =>
  lam a fun x => lam (eq y x) fun p => lam (arr w (eq y x)) fun h =>
  lam (all w fun i => eq p (app h i)) fun k =>
    let c := arr w (eq y x)
    let q := five ext w (const w (eq y x)) (const w p) h k
    carry 0 c (lam c (based w a y x p)) (const w p) (five start w a y x p) h q

theorem pathChecked : Every .empty (pathBody 0) (constantPath 0) :=
  validate (by unfold accepts; decide +kernel)
theorem liftChecked : Every .empty (liftBody 0) (arr GluingHorn.fe (arr constantPath liftPath) 0) :=
  validate (by unfold accepts; decide +kernel)
def liftOp := evaluate (liftBody 0) extProof.read (pathBody 0)
theorem liftReady : Every .empty liftOp (liftPath 0) :=
  (liftChecked.app GluingHorn.feTyped).app pathChecked

end RSTT.FlatParameters.Derivation.EdgeComposition
