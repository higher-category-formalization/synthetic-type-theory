import FlatParameters.HomPointInduction

/-! Paths of arrows with separate endpoint witnesses. The compatibility
conditions compare the specified paths, without truncating their types. -/
namespace RSTT.FlatParameters.Derivation.HomLocality
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
namespace Edge

def ends (b e a d f : Form) := Form.prod (eq (app f b) a) (eq (app f e) d)
def space (i b e t a d : Form) := Form.sum (arr i t) (ends b e a d)
def put (i b e t a d f p q : Form) :=
  pair (space i b e t a d) f (pair (ends b e a d f) p q)
def compatible (n : Nat) (t j a f g h p r : Form) :=
  Difference.criterion n t (app f j) (app g j) a p r (app h j)
def constraints (n : Nat) (i t f g h : Form) (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind i fun b => bind i fun e => bind t fun a => bind t fun d =>
  bind (eq (app f b) a) fun p => bind (eq (app f e) d) fun q =>
  bind (eq (app g b) a) fun r => bind (eq (app g e) d) fun s =>
  bind (compatible n t b a f g h p r) fun u =>
  bind (compatible n t e d f g h q s) (body b e a d p q r s u)
def matchType (n : Nat) (i t f g h : Form) :=
  constraints n i t f g h all fun b e a d p q r s _ _ =>
    eq (put i b e t a d g r s) (put i b e t a d f p q)
def motive (n : Nat) (i t : Form) :=
  lam (arr i t) fun f => lam (arr i t) fun g =>
  lam (Relative.links i f g) (matchType n i t f g)

def baseType (n : Nat) := all (U 0) fun i => all (U n) fun t =>
  all (arr i t) fun f => matchType n i t f f (Relative.pointed i f)
def base (n : Nat) := lam (Difference.deduceType n) fun k =>
  lam (U 0) fun i => lam (U n) fun t => lam (arr i t) fun f =>
  constraints n i t f f (Relative.pointed i f) lam fun b e a d p q r s u v =>
    let pack := put i b e t a d f
    let l := six k t (app f b) a p r u
    let w := six k t (app f e) d q s v
    let l' := ap (lam (eq (app f b) a) fun x => pack x s) l
    let w' := ap (lam (eq (app f e) d) (pack p)) w
    chain n (space i b e t a d) (pack r s) (pack p s) (pack p q) l' w'
def baseArgs (n : Nat) := arr (Difference.deduceType n) (baseType n)
theorem baseChecked0 : Every .empty (base 0 0) (baseArgs 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem baseChecked1 : Every .empty (base 1 0) (baseArgs 1 0) :=
  validate (by unfold accepts; decide +kernel)


end Edge
end RSTT.FlatParameters.Derivation.HomLocality
