import FlatParameters.HornRestriction
import FlatParameters.DisjunctionIntro

/-! Evaluate the two face paths on the actual interval edges.
The witnesses of the disjunction use the two injections followed
by introduction into the propositional truncation. -/
namespace RSTT.FlatParameters.Derivation.Horn
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def atPoint (a m i j h : Form) :=
  pair (tri a m) i (pair (sum a fun z => ord m z i) j h)
def lower (a b m v : Form) := lam a fun i => atPoint a m i b (app v i)
def upper (a e m w : Form) := lam a fun j => atPoint a m e j (app w j)
def thin (a m s : Form) := lam a fun i => atPoint a m i i (app s i)

def sides (a b e m v w _t x y f : Form) :=
  Form.prod (agreement a (lower a b m v) f x) (agreement a (upper a e m w) f y)
def triangle (a b e m v w t x y : Form) :=
  sum (arr (tri a m) t) (sides a b e m v w t x y)

def lowerBound (a b m : Form) := all a (ord m b)
def upperBound (a e m : Form) := all a fun j => ord m j e

def separated (a b e m t x y : Form) :=
  sum (arr (tri a m) t) fun f =>
    Form.prod
      (all (tri a m) fun z => arr (bot b z) (eq (app f z) (app x (fst z))))
      (all (tri a m) fun z => arr (top e z) (eq (app f z) (app y (fst (snd z)))))

def divide :=
  lam (introType 0) fun ins =>
  frame lam fun a b e m _ =>
  lam (U 0) fun t => lam (arr a t) fun x => lam (arr a t) fun y =>
  lam (allFaces a b e m t x y) fun z =>
    let s := tri a m
    let u := shape a b e m
    let f := fst z
    let l := lam s fun i => lam (bot b i) fun h =>
      let witness := app (snd (two ins (top e i) (bot b i))) h
      two (fst (snd z)) (pair u i witness) h
    let r := lam s fun i => lam (top e i) fun h =>
      let witness := app (fst (two ins (top e i) (bot b i))) h
      two (snd (snd z)) (pair u i witness) h
    let b₀ := all s fun i => arr (bot b i) (eq (app f i) (app x (fst i)))
    let b₁ := all s fun i => arr (top e i) (eq (app f i) (app y (fst (snd i))))
    pair (separated a b e m t x y) f (pair (Form.prod b₀ b₁) l r)

def divideType :=
  frame all fun a b e m _ => all (U 0) fun t =>
  all (arr a t) fun x => all (arr a t) fun y =>
  arr (allFaces a b e m t x y) (separated a b e m t x y)

theorem divideChecked : Every .empty (divide 0) (arr (introType 0) divideType 0) :=
  validate (by unfold accepts; decide +kernel)

def divided := Expr.two .app (divide 0) (introOp 0)
theorem dividedTyped (Γ : Env) : Judges Γ divided (divideType 0) := by
  have t : Judges Γ (divide 0) (arr (introType 0) divideType 0) := divideChecked.closed 0 Γ
  exact t.app (introTyped Γ 0)

end RSTT.FlatParameters.Derivation.Horn
