import TriangulatedSyntax.Mate

/-! Formation of the dependent transpose in every universe.
The premise is a derivation for the original family in context Xᴵ. -/
namespace RSTT.TT
open Form
set_option maxRecDepth 4500
variable {x e q p : Expr} {i j : Nat}

theorem right_typed (he : Has [] e (.univ j)) (hx : Has [] x (.univ i))
    (hq : Has [] q (Expr.fn e x)) :
    Has [] (rightMap (fixed e) (fixed x) (fixed q) 0)
      (Expr.fn (.one .repr e) (.one .repr x)) := by
  have r : Has [] (.one .repr e) (.univ j) := .reprT he
  have t := r.power
  have v : Has [(.one .repr e : Expr).power] (.var 0) (.one .repr e : Expr).power :=
    .var (by rw [lookup,Expr.constant_wk t.scope])
  have s := Has.applyClosed (.eps he) v he
  have m := Has.lam t (hq.closed.applyClosed s hx)
  rw [← Expr.constant_wk hx.scope 0] at m
  have w := mate_typed hx r m
  simp only [Expr.power,Expr.fn,Expr.constant_wk r.scope] at w
  exact w

def relativeName (x e q : Expr) :=
  let a := rightMap (fixed e) (fixed x.power) (fixed q) 0
  let b := unitAt (fixed x) 0
  Expr.bind .sigma (.one .repr e)
    (.two .ident (.two .app a (.var 0)) (.two .app b (.var 1)))

theorem relative_typed (hx : Has [] x (.univ i)) (he : Has [] e (.univ j))
    (hq : Has [] q (Expr.fn e x.power)) :
    Has [x] (relativeName x e q) (.univ (max j i)) := by
  have r : Has [] (.one .repr e) (.univ j) := .reprT he
  have s : Has [] (.one .repr x.power) (.univ i) := .reprT hx.power
  let g : Context := [.one .repr e,x]
  have a : Has g (.var 0) (.one .repr e) := .var (by simp only [g,lookup,Expr.constant_wk r.scope])
  have b : Has g (.var 1) x := .var (by simp only [g,lookup,Expr.constant_wk hx.scope,Option.map_some])
  exact .sigma r.closed (.ident s.closed
    ((right_typed he hx.power hq).closed.applyClosed a s) (hx.unit.closed.applyClosed b s))

def transpose (x p : Expr) :=
  let e := Expr.bind .sigma x.power p
  relativeName x e (.bind .lam e (.one .fst (.var 0)))

theorem transpose_typed (hx : Has [] x (.univ i)) (hp : Has [x.power] p (.univ j)) :
    Has [x] (transpose x p) (.univ (max i j)) := by
  have t := Has.sigma hx.power hp
  have v : Has [.bind .sigma x.power p] (.var 0) (.bind .sigma x.power p) :=
    .var (by rw [lookup, Expr.constant_wk t.scope])
  have d := Has.lam t (.fst v)
  have e : Has [] (.bind .lam (.bind .sigma x.power p) (.one .fst (.var 0)))
      (Expr.fn (.bind .sigma x.power p) x.power) := by
    rw [Expr.fn,Expr.constant_wk hx.power.scope]
    exact d
  have r := relative_typed hx t e
  rw [Nat.max_eq_left (Nat.le_max_left i j)] at r
  exact r


def atIndex (x p : Expr) (k : Nat) :=
  let e := Expr.bind .sigma x.power p
  let q := Expr.bind .lam e (.one .fst (.var 0))
  let a := rightMap (fixed e) (fixed x.power) (fixed q) 0
  let b := unitAt (fixed x) 0
  Expr.bind .sigma (.one .repr e)
    (.two .ident (.two .app a (.var 0)) (.two .app b (.var (k+1))))

theorem name_typed {g : Context} {k : Nat}
    (hx : Has [] x (.univ i)) (hp : Has [x.power] p (.univ j))
    (hu : ∀ r, Has (r::g) (.var (k+1)) x) :
    Has g (atIndex x p k) (.univ (max i j)) := by
  have he := Has.sigma hx.power hp
  have v : Has [.bind .sigma x.power p] (.var 0) (.bind .sigma x.power p) :=
    .var (by rw [lookup, Expr.constant_wk he.scope])
  have d := Has.lam he (.fst v)
  have q : Has [] (.bind .lam (.bind .sigma x.power p) (.one .fst (.var 0)))
      (Expr.fn (.bind .sigma x.power p) x.power) := by
    rw [Expr.fn,Expr.constant_wk hx.power.scope]
    exact d
  have s : Has [] (.one .repr x.power) (.univ i) := .reprT hx.power
  let z := Expr.one .repr (.bind .sigma x.power p)
  have r : Has [] z (.univ (max i j)) := .reprT he
  have a : Has (z::g) (.var 0) z := .var (by rw [lookup, Expr.constant_wk r.scope])
  have t := Has.sigma (r.closed (g:=g)) (.ident s.closed
    ((right_typed he hx.power q).closed.applyClosed a s) (hx.unit.closed.applyClosed (hu z) s))
  rw [Nat.max_eq_left (Nat.le_max_left i j)] at t
  exact t

end RSTT.TT
