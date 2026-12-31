import FlatParameters.Fiber38Map
import FlatParameters.PairElim

/-! A family of propositional covers of the fibers proves that a map
is an embedding. It suffices to cover the points with reflexivity as
their second component. -/
namespace RSTT.FlatParameters.Derivation.Fiber38
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 2000

def unique (x : Form) := all x fun u => all x fun v => eq u v
def emb (x y f : Form) := all y fun u => unique (Form.fiber x f u)
def canonical (x f h : Form) := pair (Form.fiber x f (app f h)) h (refl (app f h))
def recover (x y f p : Form) := all y fun z => arr (app p z) (Form.fiber x f z)
def covered (x f p g h : Form) :=
  Form.fiber (app p (app f h)) (app g (app f h)) (canonical x f h)

def args (bind : Disjunction.Binder) (k : Form → Form → Form → Form → Form → Form) :=
  bind (U 1) fun x => bind (U 0) fun y => bind (arr x y) fun f =>
  bind (arr y (U 1)) fun p => bind (recover x y f p) (k x y f p)
def criterion := args all fun x y f p g =>
  arr (all y fun z => unique (app p z)) (arr (all x (covered x f p g)) (emb x y f))

def onto (a b f : Form) := all b (Form.fiber a f)
def through := all (U 1) fun a => all (U 1) fun b => all (arr a b) fun k =>
  arr (unique a) (arr (onto a b k) (unique b))
def throughBody := lam (U 1) fun a => lam (U 1) fun b => lam (arr a b) fun k =>
  lam (unique a) fun u => lam (onto a b k) fun lift =>
  lam b fun x => lam b fun y =>
    let l := app lift x
    let r := app lift y
    let left := app k (fst l)
    let right := app k (fst r)
    chain 1 b x left y (back 1 b left x (snd l))
      (chain 1 b left right y (ap k (two u (fst l) (fst r))) (snd r))

def fromRefl := lam through fun pass => lam (PairPaths.elimType 1 0) fun split =>
  args lam fun x y f p g => lam (all y fun z => unique (app p z)) fun u =>
    lam (all x (covered x f p g)) fun c =>
    lam y fun z =>
      let target := fun z v => Form.fiber (app p z) (app g z) v
      let cases := lam x fun h => lam (eq (app f h) z) fun q =>
        let m := lam y fun z => lam (eq (app f h) z) fun r =>
          target z (pair (Form.fiber x f z) h r)
        induction 1 y (app f h) m (app c h) z q
      let w := Form.fiber x f z
      let lift := four split x (lam x fun h => eq (app f h) z) (lam w (target z)) cases
      five pass (app p z) w (app g z) (app u z) lift

theorem throughChecked : Every .empty (throughBody 0) (through 0) :=
  validate (by unfold accepts; decide +kernel)
theorem fromReflChecked : Every .empty (fromRefl 0)
    (arr through (arr (PairPaths.elimType 1 0) criterion) 0) :=
  validate (by unfold accepts; decide +kernel)

def criterionOp := evaluate (fromRefl 0) (throughBody 0) (PairPaths.Eliminate.term 1 0).read
theorem criterionTyped : Every .empty criterionOp (criterion 0) :=
  (fromReflChecked.app throughChecked).app PairPaths.large

theorem splitChecked : Every .empty (PairPaths.Eliminate.term 1 1).read (PairPaths.elimType 1 1 0) :=
  Script.verified (t:=PairPaths.Eliminate.term 1 1) (a:=PairPaths.Eliminate.goal 1 1) 65
    (by unfold Script.derivable; decide +kernel)
end RSTT.FlatParameters.Derivation.Fiber38
