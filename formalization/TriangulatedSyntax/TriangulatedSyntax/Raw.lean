/-! Raw terms for the closed classifier constructions. Bound variables
use de Bruijn indices. No free symbols or classifier constants. -/
namespace RSTT.TT

inductive Basic
| interval | lo | hi | meet | join | botLe | leTop | leSelf | orderUnique
| unit | star | empty
| intervalSet | apart
| meetComm | joinComm | meetAssoc | joinAssoc | meetAbsorb | joinAbsorb | meetDistrib
| emptyElim (level : Nat)
| pushElim (level : Nat) | sumElim (level : Nat) | truncElim (level : Nat)
deriving BEq, Repr, DecidableEq

inductive Unary
| fst | snd | refl | flat | introFlat | mapFlat | out | repr | eps | trunc | eta
deriving BEq, Repr, DecidableEq

inductive Binary
| app | ap | ident | tiny | pushout | left | right | sum
| ind (level : Nat) | flatId | ua | split
deriving BEq, Repr, DecidableEq

inductive Binder
| pi | sigma | lam | letFlat
deriving BEq, Repr, DecidableEq

inductive Expr
| var (i : Nat)
| univ (level : Nat)
| basic (c : Basic)
| bind (b : Binder) (domain body : Expr)
| one (op : Unary) (x : Expr)
| two (op : Binary) (x y : Expr)
| pack (s a b : Expr)
deriving BEq, Repr, DecidableEq

namespace Expr

def wk (k : Nat) : Expr → Expr
| .var i => .var (if i < k then i else i+1)
| .bind b a t => .bind b (wk k a) (wk (k+1) t)
| .one o t => .one o (wk k t)
| .two o t u => .two o (wk k t) (wk k u)
| .pack s t u => .pack (wk k s) (wk k t) (wk k u)
| x => x

def subst (k : Nat) (z : Expr) : Expr → Expr
| .var i => if i == k then z else .var (if i < k then i else i-1)
| .bind b a t => .bind b (subst k z a) (subst (k+1) (wk 0 z) t)
| .one o t => .one o (subst k z t)
| .two o t u => .two o (subst k z t) (subst k z u)
| .pack s t u => .pack (subst k z s) (subst k z t) (subst k z u)
| x => x

def inScope (k : Nat) : Expr → Bool
| .var i => i < k
| .bind _ a t => inScope k a && inScope (k+1) t
| .one _ t => inScope k t
| .two _ t u => inScope k t && inScope k u
| .pack s t u => inScope k s && inScope k t && inScope k u
| _ => true

theorem closed_wk (t : Expr) (k : Nat) (h : inScope k t) : wk k t = t := by
  induction t generalizing k <;> simp only [inScope, Bool.and_eq_true, decide_eq_true_eq] at h
  case var => simp [wk,h]
  case bind ih ih' => rw [wk,ih _ h.1,ih' _ h.2]
  case one ih => rw [wk,ih _ h]
  case two ih ih' => rw [wk,ih _ h.1,ih' _ h.2]
  case pack i j l => rw [wk,i _ h.1.1,j _ h.1.2,l _ h.2]
  all_goals rfl

theorem closed_subst (t z : Expr) (k : Nat) (h : inScope k t) : subst k z t = t := by
  induction t generalizing k z <;> simp only [inScope, Bool.and_eq_true, decide_eq_true_eq] at h
  case var => simp [subst,h,Nat.ne_of_lt h]
  case bind ih ih' => rw [subst,ih _ _ h.1,ih' _ _ h.2]
  case one ih => rw [subst,ih _ _ h]
  case two ih ih' => rw [subst,ih _ _ h.1,ih' _ _ h.2]
  case pack i j l => rw [subst,i _ _ h.1.1,j _ _ h.1.2,l _ _ h.2]
  all_goals rfl
end Expr

/-- Level notation for constructing de Bruijn trees. -/
abbrev Form := Nat → Expr
namespace Form
def free (i : Nat) : Form := fun n => .var (n-i-1)
def U (i : Nat) : Form := fun _ => .univ i
def constant (c : Basic) : Form := fun _ => .basic c
def unary (o : Unary) (a : Form) : Form := fun n => .one o (a n)
def binary (o : Binary) (a b : Form) : Form := fun n => .two o (a n) (b n)
def binder (o : Binder) (a : Form) (b : Form → Form) : Form :=
  fun n => .bind o (a n) (b (free n) (n+1))
def all := binder .pi
def sum := binder .sigma
def lam := binder .lam
def app := binary .app
def eq := binary .ident
def pair (s a b : Form) : Form := fun n => .pack (s n) (a n) (b n)
def fst := unary .fst
def snd := unary .snd
def flat := unary .flat
def box := unary .introFlat
def extract := unary .out
def reprT := unary .repr
def eps := unary .eps
def arr (x y : Form) : Form := all x fun _ => y
def prod (x y : Form) : Form := sum x fun _ => y
def contr (x : Form) := sum x fun a => all x fun b => eq a b
def prop (x : Form) := all x fun a => all x fun b => contr (eq a b)
def fiber (x f y : Form) := sum x fun a => eq (app f a) y
def isEquiv (x y f : Form) := all y fun b => contr (fiber x f b)
def I := constant .interval
def lo := constant .lo
def hi := constant .hi
def le (i j : Form) := eq (app (app (constant .meet) i) j) i
def pow (a : Form) := arr I a
def compose (x f g : Form) := lam x fun a => app f (app g a)
def mapI (x f : Form) := lam (pow x) fun a => compose I f a
end Form

end RSTT.TT
