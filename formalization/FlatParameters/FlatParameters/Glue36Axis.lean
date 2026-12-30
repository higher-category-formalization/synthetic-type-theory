import FlatParameters.Glue36Test

/-! Specialize the endpoint argument to the family map in the ambient context. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace A4
open RelativeGluing (Product Map sub_Product sub_Map)
open TotalContraction (eachAt testAt sub_testAt)

def axis (x a b f : Expr) (r : Bool) :=
  Expr.bind .pi x (eachAt (a.wk 0) (b.wk 0) (f.wk 0)
    (.pack (Product (x.wk 0)) (.var 0) (FlatParameters.Directed.endpoint r)))
def cond (d : Expr) :=
  Expr.bind .pi (flat I 0)
    ((Expr.two .ident (.two .app (out I 0) (.var 0)) (.one .snd (.var 1))).fn (d.wk 0))
def cell (x a b f : Expr) :=
  Expr.bind .pi (Product x) (cond (testAt a b f))
def axes (x a b f : Expr) :=
  (axis x a b f false).fn ((axis x a b f true).fn (cell x a b f))
def third (x a b : Expr) :=
  Expr.bind .pi (Map (Product x) a b) (axes (x.wk 0) (a.wk 0) (b.wk 0) (.var 0))
def second (x a : Expr) := Expr.bind .pi ((Product x).fn (.univ 0)) (third (x.wk 0) (a.wk 0) (.var 0))
def first (x : Expr) := Expr.bind .pi ((Product x).fn (.univ 0)) (second (x.wk 0) (.var 0))
def atX (n : Nat) := Expr.bind .pi (.univ n) (first (.var 0))
theorem sub_axis (s : Sub) (x a b f : Expr) (r : Bool) :
    sub s (axis x a b f r) = axis (sub s x) (sub s a) (sub s b) (sub s f) r := by
  simp only [axis,eachAt,sub,sub_invertible,sub_Product,sub_wk,FlatParameters.Directed.sub_endpoint]
  rfl
theorem sub_cell (s : Sub) (x a b f : Expr) :
    sub s (cell x a b f) = cell (sub s x) (sub s a) (sub s b) (sub s f) := by
  simp only [cell,cond,sub,sub_Product,sub_fn,sub_wk,sub_testAt]
  rfl
theorem sub_axes (s : Sub) (x a b f : Expr) :
    sub s (axes x a b f) = axes (sub s x) (sub s a) (sub s b) (sub s f) := by
  simp only [axes,sub_fn,sub_axis,sub_cell]
theorem sub_third (s : Sub) (x a b : Expr) :
    sub s (third x a b) = third (sub s x) (sub s a) (sub s b) := by
  simp only [third,sub,sub_Map,sub_Product,sub_axes,sub_wk]
  rfl
theorem sub_second (s : Sub) (x a : Expr) :
    sub s (second x a) = second (sub s x) (sub s a) := by
  simp only [second,sub,sub_fn,sub_Product,sub_third,sub_wk]
  rfl
theorem sub_first (s : Sub) (x : Expr) :
    sub s (first x) = first (sub s x) := by
  simp only [first,sub,sub_fn,sub_Product,sub_second,sub_wk]
  rfl
def prepared (n : Nat) :=
  let u := evaluate (evaluate (Test.body n).read (I 0) (lo 0)) (hi 0) (flat I 0)
  Expr.two .app u (out I 0)
theorem preparedTyped (Γ : Env) (n : Nat) (hn : n ≤ 1) :
    Judges Γ (prepared n) ((rule 0).fn (atX n)) := by
  have p := ((Test.typed Γ n hn).app (.basic .interval)).app (.basic .lo)
  have t := (p.app (.basic .hi)).app (.flat (.basic .interval))
  exact t.app (.lam (.flat (.basic .interval)) (.out .here))
end A4

end RSTT.FlatParameters.Derivation.Glue36
