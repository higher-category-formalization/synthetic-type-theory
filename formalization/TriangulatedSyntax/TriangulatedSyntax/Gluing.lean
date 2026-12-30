import TriangulatedSyntax.Check

/-! Directed gluing of a dependent family of functions, LICS §3.2.
The source and target projections exhibit the composites of the
specified edge with the two endpoint maps. -/
namespace RSTT.TT
open Form

def over (x a b : Form) := all x fun y => arr (app a y) (app b y)
def gl (a b f i : Form) :=
  sum b fun v => arr (eq i lo) (fiber a f v)
def glEdge (a b f u i : Form) :=
  pair (gl a b f i) (app f u) (lam (eq i lo) fun _ =>
    pair (fiber a f (app f u)) u (unary .refl (app f u)))
def atZero (z : Form) := fst (app (snd z) (unary .refl lo))
def atOne (z : Form) := fst z

def parameters (k : Form → Form → Form → Form) :=
  lam (U 0) fun x => lam (arr x (U 0)) fun a => lam (arr x (U 0)) fun b =>
    lam (over x a b) fun f => lam x fun y => k (app a y) (app b y) (app f y)

def specs (k : Form → Form → Form → Form) :=
  all (U 0) fun x => all (arr x (U 0)) fun a => all (arr x (U 0)) fun b =>
    all (over x a b) fun f => all x fun y => k (app a y) (app b y) (app f y)

def gluing := parameters fun a b f => lam I (gl a b f)
def distinguished := parameters fun a b f => lam a fun u => lam I (glEdge a b f u)

theorem gluing_typed : Has [] (gluing 0) (specs (fun _ _ _ => arr I (U 0)) 0) :=
  checked 50 rfl
theorem distinguished_typed :
    Has [] (distinguished 0) (specs (fun a b f => arr a (all I (gl a b f))) 0) :=
  checked 60 rfl
theorem start_typed :
    Has [] (parameters (fun a b f => lam (gl a b f lo) atZero) 0)
      (specs (fun a b f => arr (gl a b f lo) a) 0) := checked 50 rfl
theorem finish_typed :
    Has [] (parameters (fun a b f => lam (gl a b f hi) atOne) 0)
      (specs (fun a b f => arr (gl a b f hi) b) 0) := checked 50 rfl

/-- A computational path in the raw syntax. The judgments below
type-check both terms of each comparison independently. -/
inductive Red : Expr → Expr → Prop where
| refl (e) : Red e e
| trans {a b c} : Red a b → Red b c → Red a c
| fst {a b s} : Red (.one .fst (.pack s a b)) a
| snd {a b s} : Red (.one .snd (.pack s a b)) b
| beta {a b v} : Red (.two .app (.bind .lam a b) v) (Expr.subst 0 v b)
| app {f g v} : Red f g → Red (.two .app f v) (.two .app g v)
| one {a b c} : Red a b → Red (.one c a) (.one c b)
| lam {a b c} : Red a b → Red (.bind .lam c a) (.bind .lam c b)

def Compute (t u a : Form) := Has [] (t 0) (a 0) ∧ Has [] (u 0) (a 0) ∧ Red (t 0) (u 0)

theorem start_value : Compute
    (parameters fun a b f => lam a fun u => atZero (glEdge a b f u lo))
    (parameters fun a _ _ => lam a id)
    (specs fun a _ _ => arr a a) := by
  refine ⟨checked 70 rfl, checked 40 rfl, ?_⟩
  repeat apply Red.lam
  exact .trans (.one (.trans (.app .snd) .beta)) .fst

theorem finish_value : Compute
    (parameters fun a b f => lam a fun u => atOne (glEdge a b f u hi))
    (parameters fun a _ f => lam a fun u => app f u)
    (specs fun a b _ => arr a b) := by
  refine ⟨checked 70 rfl, checked 40 rfl, ?_⟩
  repeat apply Red.lam
  exact .fst

end RSTT.TT
