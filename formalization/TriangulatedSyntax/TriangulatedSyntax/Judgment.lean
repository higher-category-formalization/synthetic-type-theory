import TriangulatedSyntax.Primitives

/-! A formation fragment with only closed parameters for the flat rules.
The three projections of LICS Axiom 8 are the representing type, the
counit and invertibility of the map induced by this same counit. -/
namespace RSTT.TT
open Form
def infimum (i j : Form) := app (app (constant .meet) i) j
def supremum (i j : Form) := app (app (constant .join) i) j

def basicType : Basic → Form
| .interval | .unit | .empty => U 0
| .star => constant .unit
| .lo | .hi => I
| .meet | .join => arr I (arr I I)
| .botLe => all I fun i => le lo i
| .leTop => all I fun i => le i hi
| .leSelf => all I fun i => le i i
| .orderUnique => all I fun i => all I fun j =>
    all (le i j) fun p => all (le i j) fun q => eq p q
| .intervalSet => all I fun i => all I fun j =>
    all (eq i j) fun p => all (eq i j) fun q => eq p q
| .apart => arr (eq lo hi) (constant .empty)
| .meetComm => all I fun i => all I fun j => eq (infimum i j) (infimum j i)
| .joinComm => all I fun i => all I fun j => eq (supremum i j) (supremum j i)
| .meetAssoc => all I fun i => all I fun j => all I fun k =>
    eq (infimum (infimum i j) k) (infimum i (infimum j k))
| .joinAssoc => all I fun i => all I fun j => all I fun k =>
    eq (supremum (supremum i j) k) (supremum i (supremum j k))
| .meetAbsorb => all I fun i => all I fun j => eq (infimum i (supremum i j)) i
| .joinAbsorb => all I fun i => all I fun j => eq (supremum i (infimum i j)) i
| .meetDistrib => all I fun i => all I fun j => all I fun k =>
    eq (infimum i (supremum j k)) (supremum (infimum i j) (infimum i k))
| .emptyElim n => all (arr (constant .empty) (U n)) fun p =>
    all (constant .empty) fun z => app p z
| .pushElim i => Induction.pushout i
| .sumElim i => Induction.coproduct i
| .truncElim i => Induction.truncation i

def action (a b : Form) :=
  unary .mapFlat (lam (arr b (reprT a)) fun g => compose (pow b) (eps a) (mapI b g))

def ax8 (a b : Form) := isEquiv (flat (arr b (reprT a))) (flat (arr (pow b) a)) (action a b)

abbrev Context := List Expr

def lookup : Context → Nat → Option Expr
| [], _ => none
| a :: _, 0 => some (a.wk 0)
| _ :: g, n+1 => (lookup g n).map (Expr.wk 0)

namespace Expr

def fn (a b : Expr) := bind .pi a (wk 0 b)
def power (a : Expr) := fn (.basic .interval) a

end Expr

/-- The small formation fragment lacks J. Reserve the dependent
elimination packages for the open calculus, where the types of the
signatures themselves are checked. -/
def Basic.early : Basic → Bool
  | .pushElim _ | .sumElim _ | .truncElim _ => false
  | _ => true

/-- A partial collection of derivation rules, with no free signature.
The telescope is built from the empty context by the binder rules.
The induction principles are basic terms with propositional
computation packaged by the fibers of the restriction maps. -/
inductive Has : Context → Expr → Expr → Prop where
| var {g i a} : lookup g i = some a → Has g (.var i) a
| typeU {g} (n) : Has g (.univ n) (.univ (n+1))
| basic {g} (c : Basic) (e : c.early) : Has g (.basic c) (basicType c 0)
| pi {g a b i j} : Has g a (.univ i) → Has (a::g) b (.univ j) →
    Has g (.bind .pi a b) (.univ (max i j))
| sigma {g a b i j} : Has g a (.univ i) → Has (a::g) b (.univ j) →
    Has g (.bind .sigma a b) (.univ (max i j))
| lam {g a b t i} : Has g a (.univ i) → Has (a::g) t b →
    Has g (.bind .lam a t) (.bind .pi a b)
| app {g a b f t} : Has g f (.bind .pi a b) → Has g t a →
    Has g (.two .app f t) (Expr.subst 0 t b)
| ap {g a b f x y p} : Has g f (Expr.fn a b) → Has g x a → Has g y a →
    Has g p (.two .ident x y) →
    Has g (.two .ap f p) (.two .ident (.two .app f x) (.two .app f y))
| expand {g x y z w l r p i} :
    Has g (.two .ident (.two .app (.bind .lam l x) z) (.two .app (.bind .lam r y) w)) (.univ i) →
    Has g p (.two .ident (Expr.subst 0 z x) (Expr.subst 0 w y)) →
    Has g p (.two .ident (.two .app (.bind .lam l x) z) (.two .app (.bind .lam r y) w))
| pack {g a b s t i} : Has g (.bind .sigma a b) (.univ i) → Has g s a →
    Has g t (Expr.subst 0 s b) → Has g (.pack (.bind .sigma a b) s t) (.bind .sigma a b)
| fst {g a b t} : Has g t (.bind .sigma a b) → Has g (.one .fst t) a
| snd {g a b t} : Has g t (.bind .sigma a b) →
    Has g (.one .snd t) (Expr.subst 0 (.one .fst t) b)
| ident {g a x y i} : Has g a (.univ i) → Has g x a → Has g y a →
    Has g (.two .ident x y) (.univ i)
| refl {g a x} : Has g x a → Has g (.one .refl x) (.two .ident x x)
| sum {g a b i j} : Has g a (.univ i) → Has g b (.univ j) →
    Has g (.two .sum a b) (.univ (max i j))
| trunc {g a i} : Has g a (.univ i) → Has g (.one .trunc a) (.univ i)
| pushout {g a b c f h i j k} : Has g a (.univ i) → Has g b (.univ j) → Has g c (.univ k) →
    Has g f (Expr.fn a b) → Has g h (Expr.fn a c) → Has g (.two .pushout f h) (.univ (max i (max j k)))
| left {g a b c f h i} : Has g (.two .pushout f h) (.univ i) →
    Has g f (Expr.fn a b) → Has g h (Expr.fn a c) → Has g (.two .left f h) (Expr.fn b (.two .pushout f h))
| right {g a b c f h i} : Has g (.two .pushout f h) (.univ i) →
    Has g f (Expr.fn a b) → Has g h (Expr.fn a c) → Has g (.two .right f h) (Expr.fn c (.two .pushout f h))
| flat {g a i} : Has [] a (.univ i) → Has g (.one .flat a) (.univ i)
| introFlat {g a x} : Has [] x a → Has g (.one .introFlat x) (.one .flat a)
| out {g a x} : Has g x (.one .flat a) → Has g (.one .out x) a
| mapFlat {g a b f} : Has [] f (Expr.fn a b) →
    Has g (.one .mapFlat f) ((.one .flat a : Expr).fn (.one .flat b))
| reprT {g a i} : Has [] a (.univ i) → Has g (.one .repr a) (.univ i)
| eps {g a i} : Has [] a (.univ i) → Has g (.one .eps a) (Expr.fn (Expr.power (.one .repr a)) a)
| tiny {g a b i j} : Has [] a (.univ i) → Has [] b (.univ j) →
    Has g (.two .tiny a b) (ax8 (fun _ => a) (fun _ => b) 0)

end RSTT.TT
