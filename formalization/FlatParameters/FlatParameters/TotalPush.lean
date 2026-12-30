import FlatParameters.TotalNullity

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace TotalContraction
open Script TotalReflection

def moveType (n : Nat) := piT (U n) fun a => piT (U n) fun b => piT (arr a b) fun f =>
  arr (eqv a b f) (arr (contr a) (contr b))
def moveAlong (n : Nat) := lam (U n) fun a => lam (U n) fun b => lam (arr a b) fun f =>
  lam (eqv a b f) fun e => lam (contr a) fun c =>
    let z := app f (fst c)
    pair (contr b) z (lam b fun y =>
      let u := fst (app e y)
      let m := app f (fst u)
      let k := lam b fun v => lam (path m v) fun _ => path z v
      elim n b m k (ap f (app (snd c) (fst u))) y (snd u))
theorem moveChecked : Every .empty (moveAlong 0).read (moveType 0).read :=
  verified (t:=moveAlong 0) (a:=moveType 0) 100 (by unfold derivable; decide +kernel)

def move (n : Nat) (a b f e c : Expr) :=
  Expr.two .app (evaluate (evaluate (shift n (moveAlong 0).read) a b) f e) c
theorem moveTyped {Γ : Env} {a b f e c : Expr} {n : Nat}
    (ha : Judges Γ a (.univ n)) (hb : Judges Γ b (.univ n)) (hf : Judges Γ f (a.fn b))
    (he : Judges Γ e (invertible a b f)) (hc : Judges Γ c (contraction a)) :
    Judges Γ (move n a b f e c) (contraction b) := by
  have p : Judges Γ (shift n (moveAlong 0).read) (moveType n).read := moveChecked.closed n Γ
  have q : Judges Γ (evaluate (shift n (moveAlong 0).read) a b)
      (.bind .pi (a.fn b) ((invertible (a.wk 0) (b.wk 0) (.var 0)).fn
        ((contraction (a.wk 0)).fn (contraction (b.wk 0))))) := by
    have h := (p.app ha).app hb
    change Judges Γ _ (Expr.subst 0 b (Expr.subst 1 (a.wk 0)
      (.bind .pi ((Expr.var 1).fn (.var 0)) ((invertible (.var 2) (.var 1) (.var 0)).fn
        ((contraction (.var 2)).fn (contraction (.var 1))))))) at h
    simp only [← sub_replace, sub, sub_fn, sub_invertible, sub_contraction,
      lift, replaceAt, sub_wk, beq_self_eq_true, ite_true, Nat.reduceBEq, Nat.reduceLT, ite_false,
      Bool.false_eq_true] at h
    simp only [sub_replace, Expr.sub_wk] at h
    exact h
  have r := q.app hf
  rw [← sub_replace,sub_fn,sub_fn,sub_invertible,sub_contraction,sub_contraction] at r
  simp only [sub_replace,Expr.sub_wk,Expr.subst] at r
  exact (r.applyFn he).applyFn hc

end TotalContraction
end RSTT.FlatParameters.Derivation
