import FlatParameters.SectionDiagonal
import FlatParameters.GlueLiftSpecialize

namespace RSTT.FlatParameters.Derivation.SectionProduct
open TT TT.Form TT.Induction Disjunction Distribute
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

open GlueLift (marks select mapType project preserves unique)
open RelativeGluing (rows familyMap arrow)
def lineData (k : Disjunction.Binder) (body : Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k (mapType i) fun p => k (U 0) fun t =>
  k (arr i (arrow t)) fun d =>
  k (all t fun a => GlueLift.select i b (column i d a) (app p (column i d a))) (body i b p t d)
def keepType := all (U 0) fun i => all (arrow i) fun a =>
  all (arr (rows i a) (U 0)) fun p => all (rows i a) fun f =>
  arr (app p f) (app p (lam i (app f)))
def keep := lam (U 0) fun i => lam (arrow i) fun a =>
  lam (arr (rows i a) (U 0)) fun p => lam (rows i a) fun f =>
  lam (app p f) fun h =>
    let z := rows i a
    let u := lam i (app f)
    carry 0 z p f h u (back 0 z u f (unary .eta f))
theorem keepChecked : Every .empty (keep 0) (keepType 0) :=
  validate (by unfold accepts; decide +kernel)


def package (i b p t d x : Form) := all t fun a =>
  marks i b (column i d a) (app p (column i d a)) (app x a)
def bundle (m : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form) :=
  m (U 0) fun i => m i fun b => m (mapType i) fun p => m (U 0) fun t =>
  m (arr i (arrow t)) fun d => m (all t (app (app d b))) fun x =>
  m (package i b p t d x) (k i b p t d x)
def rowOf (t b y : Form) := lam t fun a => app (fst (app y a)) b
def component (i a y : Form) := lam i (app (fst (app y a)))
def parts (i b p t d x y : Form) :=
  Form.prod (eq (rowOf t b y) x) (all t fun a => two p (column i d a) (component i a y))
def partsType := bundle all parts
def partsBody := lam keepType fun k => lam GluingHorn.fe fun fe =>
  bundle lam fun i b p t d x y =>
    let h := lam t fun a => fst (snd (app y a))
    let u := five fe t (app d b) (rowOf t b y) x h
    let l := lam t fun a =>
      let f := fst (app y a)
      let d' := column i d a
      five k i d' (app p d') f (snd (snd (app y a)))
    pair (parts i b p t d x y) u l
def partsArgs := arr keepType (arr GluingHorn.fe partsType)
theorem partsBodyChecked : Every .empty (partsBody 0) (partsArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def bundleProof := evaluate (partsBody 0) (keep 0) extProof.read
end RSTT.FlatParameters.Derivation.SectionProduct
