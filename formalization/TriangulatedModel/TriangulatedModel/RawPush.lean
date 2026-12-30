import FlatParameters.Map

/-!
# The five source applications of the pushout primitive

Keep the final pair as an open expression while substituting the
span. This permits direct verification for arbitrary open inputs.
-/
namespace RSTT.Triangulated.Context.RawPush
open TT FlatParameters

def family (w : Expr) : Expr :=
  .bind .pi (.univ 0) (.bind .pi (.univ 0) (.bind .pi (.univ 0)
    (.bind .pi (Expr.fn (.var 2) (.var 1)) (.bind .pi (Expr.fn (.var 3) (.var 1)) w))))

def args (p a b c f h : Expr) : Expr :=
  .two .app (.two .app (.two .app (.two .app (.two .app p a) b) c) f) h

def atArgs (w a b c f h : Expr) : Expr :=
  Expr.subst 0 h (Expr.subst 1 (f.wk 0) (Expr.subst 2 ((c.wk 0).wk 0)
    (Expr.subst 3 (((b.wk 0).wk 0).wk 0) (Expr.subst 4 ((((a.wk 0).wk 0).wk 0).wk 0) w))))

theorem sub_arrow (k : Nat) (x a b : Expr) :
    Expr.subst k x (a.fn b) = (Expr.subst k x a).fn (Expr.subst k x b) := by
  rw [← sub_replace,sub_fn,sub_replace,sub_replace]

theorem twice (x y : Expr) : Expr.subst 1 y ((x.wk 0).wk 0) = x.wk 0 := by
  rw [← Expr.wk_wk _ (Nat.le_refl 0),Expr.sub_wk]

theorem thrice (x y : Expr) :
    Expr.subst 2 y (((x.wk 0).wk 0).wk 0) = (x.wk 0).wk 0 := by
  rw [← Expr.wk_wk x (Nat.le_refl 0),← Expr.wk_wk _ (show 0 ≤ 1 from by decide),
    Expr.sub_wk,Expr.wk_wk x (Nat.le_refl 0)]

theorem applied {g : Env} {p w a b c f h : Expr} (hp : Judges g p (family w))
    (ha : Judges g a (.univ 0)) (hb : Judges g b (.univ 0)) (hc : Judges g c (.univ 0))
    (hf : Judges g f (a.fn b)) (hh : Judges g h (a.fn c)) :
    Judges g (args p a b c f h) (atArgs w a b c f h) := by
  have u := ((hp.app ha).app hb).app hc
  simp only [sub_arrow,Expr.subst,Nat.reduceAdd,Nat.reduceSub,Nat.reduceLT,
    beq_self_eq_true,ite_true,ite_false,Nat.reduceBEq,Bool.false_eq_true,
    Expr.sub_wk,twice,thrice] at u
  have v := u.app hf
  simp only [sub_arrow,Expr.sub_wk,Expr.subst] at v
  exact v.app hh

open Form Induction

def paths := glue (free 0) (free 3) (free 4) 5

def proof := (let a := free 0
  let l := free 1
  let r := free 2
  let f := free 3
  let g := free 4
  let e := free 5
  let t := binary .pushout f g
  all (arr t (U 0)) fun d =>
    isEquiv (sections t d) (datum 0 a l r f g e d) (restrict 0 a l r f g e d)) 6

def body := Expr.bind .sigma paths proof

theorem signature : TT.Induction.pushout 0 0 = family body := rfl

def term (a b c f h : Expr) := args (.basic (.pushElim 0)) a b c f h

def pathsAt (a b c f h : Expr) := atArgs paths a b c f h

def proofAt (a b c f h : Expr) :=
  Expr.subst 1 (h.wk 0) (Expr.subst 2 ((f.wk 0).wk 0) (Expr.subst 3 (((c.wk 0).wk 0).wk 0)
    (Expr.subst 4 ((((b.wk 0).wk 0).wk 0).wk 0)
      (Expr.subst 5 (((((a.wk 0).wk 0).wk 0).wk 0).wk 0) proof))))

def result (a b c f h : Expr) := Expr.bind .sigma (pathsAt a b c f h) (proofAt a b c f h)

theorem push_app {g : Env} {a b c f h : Expr} (hp : Judges g (.basic (.pushElim 0))
    (TT.Induction.pushout 0 0))
    (ha : Judges g a (.univ 0)) (hb : Judges g b (.univ 0)) (hc : Judges g c (.univ 0))
    (hf : Judges g f (a.fn b)) (hh : Judges g h (a.fn c)) :
    Judges g (term a b c f h) (result a b c f h) := by
  rw [signature] at hp
  exact applied hp ha hb hc hf hh

end RSTT.Triangulated.Context.RawPush
