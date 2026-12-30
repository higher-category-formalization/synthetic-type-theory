import FlatParameters.RelativeGrid

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! Both path computations for a family on the square, with
the truncation witness left arbitrary. -/

def isSet (a : Form) := all a fun i => all a fun j => mere (eq i j)
def cut (b e i j : Form) := either (eq i e) (eq j b)
def lines (a b e d : Form) :=
  all a fun i => all a fun j => arr (cut b e i j) (two d i j)
def lowerLine (a b e l k : Form) :=
  all a fun i => all (cut b e i b) fun z => eq (three k i b z) (app l i)
def upperLine (a b e r k : Form) :=
  all a fun j => all (cut b e e j) fun z => eq (three k e j z) (app r j)
def bounded (a b e d l r : Form) :=
  sum (lines a b e d) fun k => Form.prod (lowerLine a b e l k) (upperLine a b e r k)

def evaluated :=
  lam squareType fun f =>
  grid lam fun a b e d l r h => lam (isSet a) fun s =>
    let v := two (six f a b e d l r) h s
    let k := lam a fun i => lam a fun j => fst (two v i j)
    let u := lam a fun i => app (snd (snd (two v i b))) (refl b)
    let w := lam a fun j => app (fst (snd (two v e j))) (refl e)
    pair (bounded a b e d l r) k (pair (Form.prod (lowerLine a b e l k) (upperLine a b e r k)) u w)

def evaluatedType := grid all fun a b e d l r _ =>
  arr (isSet a) (bounded a b e d l r)

theorem evaluatedChecked : Every .empty (evaluated 0) (arr squareType evaluatedType 0) :=
  validate (by unfold accepts; decide +kernel)

def lineOp := Expr.two .app (evaluated 0) squareOp
theorem lineTyped (Γ : Env) : Judges Γ lineOp (evaluatedType 0) := by
  have h : Judges Γ (evaluated 0) (arr squareType evaluatedType 0) := evaluatedChecked.closed 0 Γ
  exact h.app (squareTyped Γ)

end RSTT.FlatParameters.Derivation.Relative
