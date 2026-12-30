import TriangulatedSyntax.Mate

/-! Total space and its projection for any universe of structured types.
The base is an ordinary bound variable. -/
namespace RSTT.TT
open Form

def diagram (c : Expr) := Expr.bind .pi (.var 0) c
def groth :=
  Expr.bind .sigma (.var 1) (.one .fst (.two .app (.var 1) (.var 0)))
def projection := Expr.bind .lam groth (.one .fst (.var 0))
def program (c t : Expr) := Expr.bind .lam (.univ 0) (.bind .lam (diagram c) t)
def signature (c a : Expr) := Expr.bind .pi (.univ 0) (.bind .pi (diagram c) a)
abbrev subtype (p : Expr) := Expr.bind .sigma (.univ 0) p

variable {p : Expr} {j : Nat}
theorem diagram_typed (h : Has [] (subtype p) (.univ j)) :
    Has [.univ 0] (diagram (subtype p)) (.univ (max 0 j)) :=
  .pi (i:=0) (.var rfl) h.closed

theorem groth_typed (h : Has [] (subtype p) (.univ j)) :
    Has [diagram (subtype p),.univ 0] groth (.univ 0) := by
  let g : Context := [.var 1,diagram (subtype p),.univ 0]
  have v : Has g (.var 1) (.bind .pi (.var 2) (subtype p)) := by
    apply Has.var
    change some (Expr.bind .pi (.var 2) (Expr.wk 1 (Expr.wk 1 (subtype p)))) = _
    rw [Expr.constant_wk h.scope,Expr.constant_wk h.scope]
  have f := v.app (Has.var (i:=0) rfl)
  rw [Expr.constant_sub h.scope] at f
  exact .sigma (i:=0) (j:=0) (.var rfl) (.fst f)

theorem total_typed (h : Has [] (subtype p) (.univ j)) :
    Has [] (program (subtype p) groth) (signature (subtype p) (.univ 0)) :=
  .lam (.typeU 0) (.lam (diagram_typed h) (groth_typed h))

theorem forget_typed (h : Has [] (subtype p) (.univ j)) :
    Has [] (program (subtype p) projection) (signature (subtype p) (Expr.fn groth (.var 1))) :=
  .lam (.typeU 0) (.lam (diagram_typed h) (.lam (groth_typed h) (.fst (.var rfl))))

end RSTT.TT
