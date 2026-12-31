import FlatParameters.Fiber38Record

/-! Transport the chosen extension over an equality of records.
The output is indexed over the identity names of the specified
endpoints, so the change of the function itself computes away. -/
namespace RSTT.FlatParameters.Derivation.Fiber38
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 2000

def liftType (i l r t d m a b : Form) :=
  lam (maps d a b) fun f =>
    Form.fiber (arr i t) (read i l r t d m) (record (app d a) (app d b) f)
def sections (i l r t d m : Form) := all t fun a => all t fun b =>
  recover (paths i l r t a b) (maps d a b) (image i l r t d m a b) (liftType i l r t d m a b)
def defaultAt (i l r t d m e : Form) := canonical (arr i t) (read i l r t d m) e
def value (i l r t d m g e : Form) :=
  let y := four g (app e l) (app e r) (app m e) (defaultAt i l r t d m e)
  eq y (center i l r t d m e)
def diagonal (i l r t d m g : Form) := all (arr i t) (value i l r t d m g)
def recovery := params all fun i l r t d m =>
  arr (initial i l r t d m) (Form.sum (sections i l r t d m) (diagonal i l r t d m))

def useRecord (i l r t d m k : Form) := lam t fun a => lam t fun b =>
  lam (maps d a b) fun f =>
    let z := record (app d a) (app d b) f
    let readout := read i l r t d m
    lam (Form.fiber (arr i t) readout z) fun v =>
      let u := carry 1 triple (lam triple (dataAt i l r t d m)) (app readout (fst v))
        (fst (app k (fst v))) z (snd v)
      two u (canonical t d a) (canonical t d b)
def recoveryBody := params lam fun i l r t d m => lam (initial i l r t d m) fun k =>
  pair (Form.sum (sections i l r t d m) (diagonal i l r t d m))
    (useRecord i l r t d m k) (lam (arr i t) fun e => snd (app k e))

theorem recoveryChecked : Every .empty (recoveryBody 0) (recovery 0) :=
  validate (by unfold accepts; decide +kernel)
end RSTT.FlatParameters.Derivation.Fiber38
