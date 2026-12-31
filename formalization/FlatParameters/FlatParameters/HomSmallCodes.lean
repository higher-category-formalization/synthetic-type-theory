import FlatParameters.HomMixedRestriction

/-! Glue small codes of the paths on a square. The decoding retraction
retains the given paths on each face of the horn. -/
namespace RSTT.FlatParameters.Derivation.HomLocality
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
namespace Grid
open Relative (bounded lowerLine upperLine cut isSet)

def law (t f g : Form) := all t fun x => eq (app g (app f x)) x
def backMap (t s f : Form) := Form.sum (arr s t) (law t f)
def split (t s : Form) := Form.sum (arr t s) (backMap t s)
def code (t : Form) := Form.sum (U 0) (split t)
def smallPaths (t : Form) := all t fun x => all t fun y => code (eq x y)
def codes (a d : Form) := all a fun i => all a fun j => code (two d i j)
def small (a k : Form) := lam a fun i => lam a fun j => fst (two k i j)
def write (k i j : Form) := fst (snd (two k i j))
def read (k i j : Form) := fst (snd (snd (two k i j)))
def compute (k i j : Form) := snd (snd (snd (two k i j)))
def low (a b k l : Form) := lam a fun i => app (write k i b) (app l i)
def high (a e k r : Form) := lam a fun j => app (write k e j) (app r j)
def grid (n : Nat) (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind a fun b => bind a fun e =>
  bind (arr a (arr a (U n))) fun d => bind (codes a d) fun k =>
  bind (all a fun i => two d i b) fun l =>
  bind (all a fun j => two d e j) (body a b e d k l)

def coded (a b e k l r : Form) :=
  bounded a b e (small a k) (low a b k l) (high a e k r)
def give := lam Relative.evaluatedType fun v =>
  grid 1 lam fun a b e _ k l r => lam (eq (app r b) (app l e)) fun p =>
    app (six v a b e (small a k) (low a b k l) (high a e k r)) (ap (write k e b) p)
def givenAt := grid 1 all fun a b e _ k l r =>
  arr (eq (app r b) (app l e)) (arr (isSet a) (coded a b e k l r))
theorem giveChecked : Every .empty (give 0) (arr Relative.evaluatedType givenAt 0) :=
  validate (by unfold accepts; decide +kernel)
def giveOp := Expr.two .app (give 0) Relative.lineOp
theorem giveTyped (Γ : Env) : Judges Γ giveOp (givenAt 0) :=
  (giveChecked.closed 0 Γ).app (Relative.lineTyped Γ)

def lift (a b e k z : Form) := lam a fun i => lam a fun j =>
  lam (cut b e i j) fun u => app (read k i j) (three (fst z) i j u)
def recover (d k i j u v p : Form) :=
  let g := read k i j
  chain 1 (two d i j) (app g u) (app g (app (write k i j) v)) v (ap g p)
    (app (compute k i j) v)
def lower := grid 1 lam fun a b e d k l r =>
  lam (coded a b e k l r) fun z => lam a fun i => lam (cut b e i b) fun u =>
    recover d k i b (three (fst z) i b u) (app l i) (two (fst (snd z)) i u)
def upper := grid 1 lam fun a b e d k l r =>
  lam (coded a b e k l r) fun z => lam a fun j => lam (cut b e e j) fun u =>
    recover d k e j (three (fst z) e j u) (app r j) (two (snd (snd z)) j u)
def lowerAt := grid 1 all fun a b e _ k l r =>
  all (coded a b e k l r) fun z => lowerLine a b e l (lift a b e k z)
def upperAt := grid 1 all fun a b e _ k l r =>
  all (coded a b e k l r) fun z => upperLine a b e r (lift a b e k z)
theorem lowerChecked : Every .empty (lower 0) (lowerAt 0) :=
  validate (by unfold accepts; decide +kernel)
theorem upperChecked : Every .empty (upper 0) (upperAt 0) :=
  validate (by unfold accepts; decide +kernel)

end Grid
end RSTT.FlatParameters.Derivation.HomLocality
