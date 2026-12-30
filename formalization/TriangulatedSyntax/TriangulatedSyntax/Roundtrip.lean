import TriangulatedSyntax.Mate

/-! The section and retraction of the action of A8. All the variables of
the two composites range over modal function types. -/
namespace RSTT.TT
open Form

def fromType (a b : Form) := flat (arr b (reprT a))
def toType (a b : Form) := flat (arr (pow b) a)
def atMap (a b f : Form) := app (action a b) f
def overMap (a b f : Form) := fiber (fromType a b) (action a b) f
def firstCenter (a b f : Form) := fst (app (binary .tiny a b) f)
def flatInverse (a b f : Form) := fst (firstCenter a b f)

variable {a b : Expr} {i j : Nat}
set_option maxRecDepth 4500
set_option maxHeartbeats 600000

theorem source (ha : Has [] a (.univ i)) (hb : Has [] b (.univ j)) :
    Has [] (fromType (fixed a) (fixed b) 0) (.univ (max j i)) :=
  .flat (.pi hb (Has.reprT ha))

theorem target (ha : Has [] a (.univ i)) (hb : Has [] b (.univ j)) :
    Has [] (toType (fixed a) (fixed b) 0) (.univ (max j i)) := by
  have p := hb.power
  rw [Expr.power,Expr.fn,Expr.constant_wk hb.scope] at p
  exact .flat (.pi p ha.closed)

def underlying (a b : Form) :=
  lam (arr b (reprT a)) fun g => compose (pow b) (eps a) (mapI b g)

theorem ordinary_action (ha : Has [] a (.univ i)) (hb : Has [] b (.univ j)) :
    Has [] (underlying (fixed a) (fixed b) 0)
      (Expr.fn (Expr.fn b (.one .repr a)) (Expr.fn b.power a)) := by
  have r : Has [] (.one .repr a) (.univ i) := .reprT ha
  have m := Has.pi hb (r.closed (g:=[b]))
  let d := Expr.bind .pi b (.one .repr a)
  have n := hb.power
  have vb : Has [b.power,d] (.var 0) b.power :=
    .var (by rw [lookup, Expr.constant_wk n.scope])
  have ma' : Has [b.power,d] (.bind .lam b.power (.bind .lam (.basic .interval)
       (.two .app (.var 3) (.two .app (.var 1) (.var 0))))) (Expr.fn b.power (.one .repr a : Expr).power) := by
    let e' := [Expr.basic .interval,b.power,b.power,d]
    have m' : Has e' (.var 3) (Expr.fn b (.one .repr a)) := by
      rw [Expr.fn,Expr.constant_wk r.scope]
      exact .var (by simp only [e',d,lookup,Option.map_some,Expr.constant_wk m.scope])
    have t' : Has e' (.var 1) b.power :=
      .var (by simp only [e',lookup,Option.map_some,Expr.constant_wk n.scope])
    have k' := m'.applyClosed (t'.applyClosed (Has.var (i:=0) rfl) hb) r
    simp only [e',Expr.fn,Expr.power,Expr.wk,Expr.constant_wk ha.scope,Expr.constant_wk hb.scope] at k' ⊢
    have n' := n
    rw [Expr.power,Expr.fn,Expr.constant_wk hb.scope] at n'
    exact .lam n'.closed (.lam (.basic .interval rfl) k')
  have z := Has.lam m (.lam n.closed (Has.applyClosed (.eps ha)
      (ma'.applyClosed vb r.power) ha))
  simp only [Expr.fn,Expr.power,Expr.wk,Expr.constant_wk ha.scope,Expr.constant_wk hb.scope] at z ⊢
  exact z

theorem act (ha : Has [] a (.univ i)) (hb : Has [] b (.univ j)) :
    Has [] (action (fixed a) (fixed b) 0)
      (Expr.fn (fromType (fixed a) (fixed b) 0) (toType (fixed a) (fixed b) 0)) := by
  have f := ordinary_action ha hb
  have m := Has.mapFlat (g:=[]) f
  simp only [Expr.power,Expr.fn,Expr.wk,Expr.constant_wk ha.scope,Expr.constant_wk hb.scope,
    fromType,toType,arr,pow,flat,unary,all,binder,I,constant,reprT,fixed] at m ⊢
  exact m

/-- Fiber, with a closed domain and map, in the context of an arbitrary target y. -/
def inverseImage (d f y : Expr) :=
  Expr.bind .sigma d (.two .ident (.two .app f (.var 0)) (Expr.wk 0 y))

def contraction (d : Expr) :=
  Expr.bind .sigma d (.bind .pi (d.wk 0) (.two .ident (.var 1) (.var 0)))

def invertible (d r f : Expr) :=
  Expr.bind .pi r (contraction (inverseImage d f (.var 0)))

abbrev src (a b : Expr) := fromType (fixed a) (fixed b) 0
abbrev dst (a b : Expr) := toType (fixed a) (fixed b) 0
abbrev forward (a b : Expr) := action (fixed a) (fixed b) 0

theorem tiny_inv (ha : Has [] a (.univ i)) (hb : Has [] b (.univ j)) :
    Has [] (.two .tiny a b) (invertible (src a b) (dst a b) (forward a b)) := by
  have s := Expr.constant_wk (source ha hb).scope
  have r := Expr.constant_wk (act ha hb).scope
  unfold invertible contraction
  change Has [] _ (.bind .pi _ (.bind .sigma _
    (.bind .pi (.bind .sigma (Expr.wk 0 (src a b)) (.two .ident
       (.two .app (Expr.wk 1 (forward a b)) (.var 0)) (.var 2))) _)))
  rw [s,r]
  exact .tiny ha hb

end RSTT.TT
