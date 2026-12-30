import FlatParameters.Operations

/-! The motive and the type of the based path eliminator.
Both the changing endpoint and its path are explicit arguments. -/
namespace RSTT.FlatParameters
open TT

def identAt (x : Expr) := Expr.two .ident (x.wk 0) (.var 0)
def motive (j : Nat) (a x : Expr) :=
  Expr.bind .pi a ((identAt x).fn (.univ j))

def evaluate (b y p : Expr) := Expr.two .app (.two .app b y) p

def indType (j : Nat) (a x : Expr) :=
  let atRefl := evaluate (.var 0) (x.wk 0) (.one .refl (x.wk 0))
  let result := Expr.bind .pi (a.wk 0) (.bind .pi (identAt (x.wk 0))
    (evaluate (.var 2) (.var 1) (.var 0)))
  Expr.bind .pi (motive j a x) (atRefl.fn result)

theorem ren_indType (r : Ren) (j : Nat) (a x : Expr) :
    rename r (indType j a x) = indType j (rename r a) (rename r x) := by
  simp only [indType,motive,evaluate,identAt,rename,ren_fn,ren_wk]
  rfl

theorem sub_indType (s : Sub) (j : Nat) (a x : Expr) :
    sub s (indType j a x) = indType j (sub s a) (sub s x) := by
  simp only [indType,motive,evaluate,identAt,sub,sub_fn,sub_wk]
  rfl

end RSTT.FlatParameters
