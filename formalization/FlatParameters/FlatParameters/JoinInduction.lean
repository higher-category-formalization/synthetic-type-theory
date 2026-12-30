import FlatParameters.DisjunctionChoice
import FlatParameters.PushOperation

/-! A join induction principle in which the matching condition is
indexed by two variables. The β laws are extracted by evaluation of
the path in the full type of dependent pushout data. -/
namespace RSTT.FlatParameters.Derivation.Disjunction
open TT TT.Form TT.Induction
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


abbrev Binder := Form → (Form → Form) → Form
abbrev Family := Form → Form → Form → Form → Form → Form → Form

def first (p q : Form) := lam (Form.prod p q) fst
def second (p q : Form) := lam (Form.prod p q) snd

def span (i : Nat) (bind : Binder) (body : Family) :=
  bind (U i) fun p => bind (U i) fun q => bind (U i) fun t =>
  bind (arr p t) fun l => bind (arr q t) fun r =>
    bind (all (Form.prod p q) fun z => eq (app l (app (first p q) z)) (app r (app (second p q) z))) (body p q t l r)

def matching (i : Nat) (p q t l r g d u v z : Form) :=
  over i t d (app l (app (first p q) z)) (app u (app (first p q) z)) (app r (app (second p q) z)) (app v (app (second p q) z)) (app g z)

def dataAt (i : Nat) (p q t l r g d : Form) :=
  sum (side p l d) fun u => sum (side q r d) fun v =>
    all (Form.prod p q) (matching i p q t l r g d u v)

def rawRestrict (i : Nat) (p q t l r g d : Form) :=
  lam (Induction.sections t d) fun f =>
    let u := restrictTo p l f
    let v := restrictTo q r f
    let w := sum (side q r d) fun v => all (Form.prod p q) (matching i p q t l r g d u v)
    pair (dataAt i p q t l r g d) u (pair w v
      (lam (Form.prod p q) fun z => Induction.action i t d f (app l (app (first p q) z)) (app r (app (second p q) z)) (app g z)))

def rule (i : Nat) (p q t l r g : Form) :=
  all (arr t (U i)) fun d =>
    isEquiv (Induction.sections t d) (dataAt i p q t l r g d) (rawRestrict i p q t l r g d)

def agreement (a l f u : Form) := all a fun x => eq (app f (app l x)) (app u x)
def completed (p q t l r d u v : Form) :=
  sum (Induction.sections t d) fun f => Form.prod (agreement p l f u) (agreement q r f v)
def response (i : Nat) (p q t l r g : Form) :=
  all (arr t (U i)) fun d =>
  all (dataAt i p q t l r g d) fun z => completed p q t l r d (fst z) (fst (snd z))

def readBoundaries (i : Nat) :=
  span i lam fun p q t l r g => lam (rule i p q t l r g) fun h =>
  lam (arr t (U i)) fun d =>
  let w := dataAt i p q t l r g d
  lam w fun z =>
  let b := fst (two h d z)
  let f := fst b
  let left := lam p fun x => binary .ap (lam w fun k => app (fst k) x) (snd b)
  let right := lam q fun y => binary .ap (lam w fun k => app (fst (snd k)) y) (snd b)
  let a := fst z
  let c := fst (snd z)
  pair (completed p q t l r d a c) f
    (pair (Form.prod (agreement p l f a) (agreement q r f c)) left right)

def boundariesType (i : Nat) := span i all fun p q t l r g =>
  arr (rule i p q t l r g) (response i p q t l r g)

theorem readChecked : Every .empty (readBoundaries 0 0) (boundariesType 0 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Disjunction
