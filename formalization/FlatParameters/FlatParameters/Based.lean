import FlatParameters.Rules

/-! Instantiate the two binders of the motive in the original context. -/
namespace RSTT.FlatParameters
open TT
namespace Judges
variable {Γ : Env} {a m x y d p : Expr} {i l : Nat}

theorem based (ha : Judges Γ a (.univ i)) (hx : Judges Γ x a)
    (hm : Judges Γ m (motive l a x)) (hd : Judges Γ d (evaluate m x (.one .refl x)))
    (hy : Judges Γ y a) :
    Judges Γ (.two .app (evaluate (.two (.ind l) a x) m d) y)
      (.bind .pi (.two .ident x y) (evaluate (m.wk 0) (y.wk 0) (.var 0))) := by
  have k := (Judges.ind l ha hx).app hm
  let r := Expr.bind .pi (a.wk 0) (.bind .pi (identAt (x.wk 0))
    (evaluate (.var 2) (.var 1) (.var 0)))
  change Judges Γ _ (Expr.subst 0 m
    ((evaluate (.var 0) (x.wk 0) (.one .refl (x.wk 0))).fn r)) at k
  rw [← sub_replace, sub_fn, sub_replace, sub_replace r] at k
  simp only [evaluate,Expr.subst,Expr.sub_wk,beq_self_eq_true,ite_true] at k
  have t := k.app hd
  rw [Expr.sub_wk] at t
  have f := Expr.wk_wk x (Nat.le_refl 0)
  unfold r identAt evaluate at t
  rw [← f] at t
  simp only [Expr.subst, Expr.sub_wk,Nat.reduceAdd, Nat.reduceSub,Nat.reduceLT,
    Nat.reduceBEq,Bool.false_eq_true,ite_false,ite_true] at t
  have u := t.app hy
  rw [Expr.subst,Expr.subst,Expr.sub_wk] at u
  rw [← Expr.wk_wk m (Nat.le_refl 0)] at u
  simp only [Expr.subst,Expr.sub_wk] at u
  exact u

theorem j (ha : Judges Γ a (.univ i)) (hx : Judges Γ x a)
    (hm : Judges Γ m (motive l a x)) (hd : Judges Γ d (evaluate m x (.one .refl x)))
    (hy : Judges Γ y a) (hp : Judges Γ p (.two .ident x y)) :
    Judges Γ (evaluate (evaluate (.two (.ind l) a x) m d) y p) (evaluate m y p) := by
  have u := (based ha hx hm hd hy).app hp
  simp only [evaluate,Expr.subst,Expr.sub_wk] at u
  exact u

end Judges
end RSTT.FlatParameters
