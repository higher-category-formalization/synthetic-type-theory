import FlatParameters.Fiber38Point

/-! Each arrow record with two chosen endpoint names has an
associated fixed-endpoint fiber. The chosen names live in propositions,
so the canonical point at a readout extends over all choices. -/
namespace RSTT.FlatParameters.Derivation.Fiber38
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 2000

def tail (a : Form) := Form.sum (U 0) (arr a)
def triple := Form.sum (U 0) tail
def record (a b f : Form) := pair triple a (pair (tail a) b f)
def read (i l r t d m : Form) := lam (arr i t) fun e =>
  record (app d (app e l)) (app d (app e r)) (app m e)
def change (z x y : Form) :=
  let a := fst z
  let b := fst (snd z)
  let f := snd (snd z)
  let u := snd x
  let v := snd y
  fun d : Form =>
    let c := app d (fst x)
    let e := app d (fst y)
    let mid := carry 0 (U 0) (lam (U 0) fun w => arr w b) a f c (back 1 (U 0) c a u)
    carry 0 (U 0) (lam (U 0) (arr c)) b mid e (back 1 (U 0) e b v)

def left (t d z : Form) := Form.fiber t d (fst z)
def right (t d z : Form) := Form.fiber t d (fst (snd z))
def required (i l r t d m z x y : Form) :=
  let a := fst x
  let b := fst y
  Form.fiber (paths i l r t a b) (image i l r t d m a b) (change z x y d)
def dataAt (i l r t d m z : Form) :=
  all (left t d z) fun x => all (right t d z) (required i l r t d m z x)
def flagged (i l r t e a b p q : Form) :=
  pair (paths i l r t a b) e (pair (boundary l r e a b) p q)
def center (i l r t d m e : Form) :=
  let a := app e l
  let b := app e r
  let h := flagged i l r t e a b (refl a) (refl b)
  canonical (paths i l r t a b) (image i l r t d m a b) h
def withValue (i l r t d m e : Form) :=
  let z := app (read i l r t d m) e
  Form.sum (dataAt i l r t d m z) fun w =>
    eq (two w (canonical t d (app e l)) (canonical t d (app e r))) (center i l r t d m e)
def initial (i l r t d m : Form) := all (arr i t) (withValue i l r t d m)
def start := params all fun i l r t d m => arr (emb t (U 0) d) (initial i l r t d m)
def startBody := lam extend fun ext => params lam fun i l r t d m =>
  lam (emb t (U 0) d) fun h => lam (arr i t) fun e =>
    let z := app (read i l r t d m) e
    let a := left t d z
    let b := right t d z
    let k := lam a fun x => lam b (required i l r t d m z x)
    let j := six ext a b k (canonical t d (app e l)) (canonical t d (app e r))
      (center i l r t d m e)
    two j (app h (app d (app e l))) (app h (app d (app e r)))

theorem startChecked : Every .empty (startBody 0) (arr extend start 0) :=
  validate (by unfold accepts; decide +kernel)
def startOp := Expr.two .app (startBody 0) extendOp
theorem startTyped : Every .empty startOp (start 0) := startChecked.app extendTyped
end RSTT.FlatParameters.Derivation.Fiber38
