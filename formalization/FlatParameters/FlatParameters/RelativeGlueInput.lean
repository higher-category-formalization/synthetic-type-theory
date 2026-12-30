import FlatParameters.RelativeGlueSpecial

/-! Restrict to an arbitrary triangle in X × I. The interval
component extends to a square by the sorted triangle retraction.
Transport only the interval component back to the original one. -/
namespace RSTT.FlatParameters.Derivation.RelativeGluing
open TT TT.Form TT.Induction Disjunction
open GluingHorn (onAny mapTo)
set_option maxRecDepth 25000
set_option maxHeartbeats 4300000

def product (x a : Form) := Form.prod x a
def family (x a b f g h : Form) := lam (product x a) fun z =>
  glued (app f (fst z)) (app g (fst z)) (app h (fst z)) (eq (snd z) b)

def graph (n : Nat) (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form) :=
  bind (U n) fun x => bind (arrow x) fun f => bind (arrow x) fun g =>
  bind (familyMap x f g) (body x f g)

def innerRule (n : Nat) (a t b s p : Form) :=
  graph n all fun x f g h =>
    arr (atEach x s f) (arr (atEach x s g)
      (arr (onAny t x f p) (arr (onAny t x g p)
        (onAny t (product x a) (family x a b f g h) p))))

def sortType (a t : Form) := arr a (arr a t)
def retract (t l r k : Form) :=
  all t fun i => eq i (two k (app l i) (app r i))
def innerType (n : Nat) := params all fun a t b l r s p =>
  all (sortType a t) fun k => arr (retract t l r k)
    (arr (labels a t b l r s p) (innerRule n a t b s p))

def baseAtTriangle (t m : Form) := lam t fun i => fst (app m i)
def cutAlong (t b f g h v : Form) := glueAt t f g h (lam t fun i => eq (app v i) b)

def innerBody (n : Nat) := lam GluingHorn.fe fun ext =>
  params lam fun a t b l r s p => lam (sortType a t) fun k =>
  lam (retract t l r k) fun backTo => lam (labels a t b l r s p) fun cut =>
  graph n lam fun x f g h =>
  lam (atEach x s f) fun u => lam (atEach x s g) fun v =>
  lam (onAny t x f p) fun e => lam (onAny t x g p) fun d =>
  lam (arr t (product x a)) fun m =>
    let z := baseAtTriangle t m
    let first := mapTo t f z
    let second := mapTo t g z
    let transform := mapTo t h z
    let ordinate := lam t fun i => snd (app m i)
    let line := lam a fun i => lam a fun j => app ordinate (two k i j)
    let fromSquare := lam t fun i => two line (app l i) (app r i)
    let sim := fun h => lam t fun i => app h (app z i)
    let w := four (four cut first second transform line) (sim u) (sim v) (app e z) (app d z)
    let eqn := five ext t (const t a) ordinate fromSquare
      (lam t fun i => ap ordinate (app backTo i))
    let goal := lam (arr t a) fun i => app p (cutAlong t b first second transform i)
    carry 0 (arr t a) goal fromSquare w ordinate (Disjunction.back 0 (arr t a) ordinate fromSquare eqn)

def innerArgs (n : Nat) := arr GluingHorn.fe (innerType n)
theorem innerSmall : Every .empty (innerBody 0 0) (innerArgs 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem innerLarge : Every .empty (innerBody 1 0) (innerArgs 1 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.RelativeGluing
