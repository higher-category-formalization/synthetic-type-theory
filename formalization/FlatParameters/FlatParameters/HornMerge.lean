import FlatParameters.HornCocones
import FlatParameters.ConeMerge

namespace RSTT.FlatParameters.Derivation.Seam
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

/-! Remove the proof parameter after restriction. -/

def compatible (a b e m t x y h : Form) :=
  sum (arr (tri a m) t) fun f => all (tri a m) fun u =>
    pathPair b e t x y h u (app f u)

def eraseProof :=
  lam mergeType fun k => frame lam fun a b e m _ =>
  arrows lam a b e fun t x y h => lam (withProof a b e m t x y h) fun u =>
    let f := fst u
    let d := lam (tri a m) fun z =>
      let v := six k (top e z) (bot b z) t (leftValue e y z)
        (rightValue b x z) (corner b e t x y h z)
      two v (app f z) (app (snd u) z)
    pair (compatible a b e m t x y h) f d

def eraseType := frame all fun a b e m _ =>
  arrows all a b e fun t x y h =>
    arr (withProof a b e m t x y h) (compatible a b e m t x y h)

theorem eraseChecked : Every .empty (eraseProof 0) (arr mergeType eraseType 0) :=
  validate (by unfold accepts; decide +kernel)

def eraseOp := Expr.two .app (eraseProof 0) mergeOp
theorem eraseTyped (Γ : Env) : Judges Γ eraseOp (eraseType 0) := by
  have t : Judges Γ (eraseProof 0) (arr mergeType eraseType 0) := eraseChecked.closed 0 Γ
  exact t.app (mergeTyped Γ)

end RSTT.FlatParameters.Derivation.Seam
