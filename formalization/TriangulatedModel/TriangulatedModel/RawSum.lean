import TriangulatedModel.RawPush

/-! # Source applications of the binary coproduct rule -/
namespace RSTT.Triangulated.Context.RawSum
open TT FlatParameters
open TT.Form TT.Induction

def evidence := (let a := free 0
  let b := free 1
  let l := free 2
  let r := free 3
  let t := binary .sum a b
  all (arr t (U 0)) fun d =>
    let w := prod (side a l d) (side b r d)
    isEquiv (sections t d) w (lam (sections t d) fun h =>
      pair w (restrictTo a l h) (restrictTo b r h))) 4

def L := Expr.fn (.var 1) (.two .sum (.var 1) (.var 0))
def R := Expr.fn (.var 1) (.two .sum (.var 2) (.var 1))

def body := Expr.bind .sigma L (.bind .sigma R evidence)

theorem signature :
    TT.Induction.coproduct 0 0 = Expr.bind .pi (.univ 0) (.bind .pi (.univ 0) body) := rfl

def term (a b : Expr) := Expr.two .app (.two .app (.basic (.sumElim 0)) a) b
def L' (a b : Expr) := a.fn (.two .sum a b)
def R' (a b : Expr) := (b.fn (.two .sum a b)).wk 0
def E' (a b : Expr) :=
  Expr.subst 2 ((b.wk 0).wk 0) (Expr.subst 3 (((a.wk 0).wk 0).wk 0) evidence)
def result (a b : Expr) :=
  Expr.bind .sigma (L' a b) (.bind .sigma (R' a b) (E' a b))
def tail (a b : Expr) :=
  Expr.subst 0 (.one .fst (term a b)) (.bind .sigma (R' a b) (E' a b))

theorem tail_eq (a b : Expr) :
    tail a b = Expr.bind .sigma (b.fn (.two .sum a b))
      (Expr.subst 1 ((Expr.one .fst (term a b)).wk 0) (E' a b)) := by
  rw [tail,Expr.subst,R',Expr.sub_wk]

theorem sum_app {g : Env} {a b : Expr}
    (hp : Judges g (.basic (.sumElim 0)) (TT.Induction.coproduct 0 0))
    (ha : Judges g a (.univ 0)) (hb : Judges g b (.univ 0)) :
    Judges g (term a b) (result a b) := by
  rw [signature] at hp
  have t := (hp.app ha).app hb
  simp only [body,L,R,RawPush.sub_arrow,Expr.subst,Nat.reduceAdd,Nat.reduceSub,Nat.reduceLT,
    beq_self_eq_true,ite_true,ite_false,Nat.reduceBEq,Bool.false_eq_true,
    Expr.sub_wk,RawPush.twice] at t
  rw [result,R',wk_fn]
  exact t

end RSTT.Triangulated.Context.RawSum
