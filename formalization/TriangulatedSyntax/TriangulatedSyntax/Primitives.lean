import TriangulatedSyntax.Raw

/-! Signatures for dependent elimination with propositional computation.
The data include the glue on the actual pushout injections. For each
motive we specify invertibility of the actual restriction. -/
namespace RSTT.TT.Induction
open Form

def induction (i : Nat) (a x m d y p : Form) :=
  app (app (app (app (binary (.ind i) a x) m) d) y) p

def carry (i : Nat) (a d x u y p : Form) :=
  induction i a x (lam a fun t => lam (eq x t) fun _ => app d t) u y p

def over (i : Nat) (a d x u y v p : Form) := eq (carry i a d x u y p) v

def action (i : Nat) (a d f x y p : Form) :=
  induction i a x (lam a fun t => lam (eq x t) fun q =>
    over i a d x (app f x) t (app f t) q)
    (unary .refl (app f x)) y p

def spans (i : Nat) (b : Form → Form → Form → Form → Form → Form) :=
  all (U i) fun a => all (U i) fun l => all (U i) fun r =>
    all (arr a l) fun f => all (arr a r) (b a l r f)

def glue (a f g : Form) :=
  all a fun x => eq (app (binary .left f g) (app f x)) (app (binary .right f g) (app g x))

def side (b l d : Form) := all b fun x => app d (app l x)
def restrictTo (b l h : Form) := lam b fun x => app h (app l x)

def joint (i : Nat) (a f g e d u v : Form) :=
  all a fun x => over i (binary .pushout f g) d
    (app (binary .left f g) (app f x)) (app u (app f x))
    (app (binary .right f g) (app g x)) (app v (app g x)) (app e x)

def ends (i : Nat) (a r f g e d u : Form) :=
  sum (side r (binary .right f g) d) (joint i a f g e d u)

def datum (i : Nat) (a l r f g e d : Form) :=
  sum (side l (binary .left f g) d) (ends i a r f g e d)

def sections (a d : Form) := all a (app d)

def restrict (i : Nat) (a l r f g e d : Form) :=
  let t := binary .pushout f g
  let j := binary .left f g
  let k := binary .right f g
  lam (sections t d) fun h =>
    let u := restrictTo l j h
    let v := restrictTo r k h
    pair (datum i a l r f g e d) u (pair (ends i a r f g e d u) v
      (lam a fun x => action i t d h (app j (app f x)) (app k (app g x)) (app e x)))

def pushout (i : Nat) := spans i fun a l r f g =>
  let t := binary .pushout f g
  sum (glue a f g) fun e => all (arr t (U i)) fun d =>
    isEquiv (sections t d) (datum i a l r f g e d) (restrict i a l r f g e d)

def coproduct (i : Nat) := all (U i) fun a => all (U i) fun b =>
  let t := binary .sum a b
  sum (arr a t) fun l => sum (arr b t) fun r => all (arr t (U i)) fun d =>
    let w := prod (side a l d) (side b r d)
    isEquiv (sections t d) w (lam (sections t d) fun h =>
      pair w (restrictTo a l h) (restrictTo b r h))

def mere (a : Form) := all a fun u => all a (eq u)

def truncation (i : Nat) := all (U i) fun a =>
  let t := unary .trunc a
  sum (arr a t) fun inc => prod (mere t) (all (arr t (U i)) fun d =>
    arr (all t fun x => mere (app d x))
      (isEquiv (sections t d) (side a inc d)
        (lam (sections t d) (restrictTo a inc))))

end RSTT.TT.Induction
