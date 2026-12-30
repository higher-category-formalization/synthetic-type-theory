import TriangulatedModel.RawPush

/-! # Opening the source truncation primitive -/
namespace RSTT.Triangulated.Context.RawTrunc
open TT FlatParameters
open TT.Form TT.Induction

def P := mere (unary .trunc (free 0)) 2
def D := (let a := free 0
  let t := unary .trunc a
  let inc := free 1
  all (arr t (U 0)) fun d =>
    arr (all t fun x => mere (app d x))
      (isEquiv (sections t d) (side a inc d)
        (lam (sections t d) (restrictTo a inc)))) 3

def body := Expr.bind .sigma (Expr.fn (.var 0) (.one .trunc (.var 0))) (.bind .sigma P D)

theorem signature : TT.Induction.truncation 0 0 = Expr.bind .pi (.univ 0) body := rfl

def term (a : Expr) := Expr.two .app (.basic (.truncElim 0)) a
def first (a : Expr) := Expr.one .fst (term a)
def both (a : Expr) := Expr.one .snd (term a)
def P' (a : Expr) := Expr.subst 1 (a.wk 0) P
def D' (a : Expr) := Expr.subst 2 ((a.wk 0).wk 0) D
def result (a : Expr) := Expr.bind .sigma (a.fn (.one .trunc a)) (.bind .sigma (P' a) (D' a))

def property (a : Expr) := Expr.subst 0 (first a) (P' a)
def elimination (a : Expr) := Expr.subst 1 ((first a).wk 0) (D' a)
def evidence (a : Expr) := Expr.subst 0 (.one .fst (both a)) (elimination a)

theorem result_eq (a : Expr) : Expr.subst 0 a body = result a := by
  rw [body,Expr.subst,RawPush.sub_arrow];rfl

end RSTT.Triangulated.Context.RawTrunc
