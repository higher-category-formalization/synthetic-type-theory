import FlatParameters.GlueSquarePoint

namespace RSTT.FlatParameters.Derivation.GlueSquares
open TT
set_option maxRecDepth 35000
set_option maxHeartbeats 5900000
set_option pp.maxSteps 1000

open RelativeGluing (Map Glue Product mapping sub_Map productTyped glueTyped)
open Diagram38 (R RTyped record)
open TotalContraction (onTotal eachAt testAt)
variable {Γ : Env} {x a b c d f g h k u v p z : Expr}

open Transpose (add)
def cond (a f g h k : Expr) := Expr.bind .pi a
  (.two .ident (twice (k.wk 0) (f.wk 0) (.var 0)) (twice (g.wk 0) (h.wk 0) (.var 0)))
theorem sub_cond (s : Sub) (a f g h k : Expr) :
    sub s (cond a f g h k) = cond (sub s a) (sub s f) (sub s g) (sub s h) (sub s k) := by
  simp only [cond,twice,sub,sub_wk]; rfl
def args (a b c d f g h k u v p : Expr) :=
  let s := add (add (add (add (fun _ => .univ 0) a) b) c) d
  add (add (add (add (add (add (add s f) g) h) k) u) v) p

theorem assigned (ha : Judges Γ a (.univ 0)) (hb : Judges Γ b (.univ 0))
    (hc : Judges Γ c (.univ 0)) (hd : Judges Γ d (.univ 0))
    (hf : Judges Γ f (a.fn b)) (hg : Judges Γ g (c.fn d))
    (hh : Judges Γ h (a.fn c)) (hk : Judges Γ k (b.fn d))
    (hu : Judges Γ u (invertible a c h)) (hv : Judges Γ v (invertible b d k))
    (hp : Judges Γ p (cond a f g h k)) :
    SubOK Open.scope.env Γ (args a b c d f g h k u v p) := by
  unfold Open.scope args
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    change Judges Γ p (sub _ (cond (.var 9) (.var 5) (.var 4) (.var 3) (.var 2)))
    rw [sub_cond]
    exact hp)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    change Judges Γ v (sub _ (invertible (.var 7) (.var 5) (.var 1)))
    rw [sub_invertible]
    exact hv)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    change Judges Γ u (sub _ (invertible (.var 7) (.var 5) (.var 1)))
    rw [sub_invertible]
    exact hu)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    change Judges Γ _ (sub _ ((Expr.var 5).fn (.var 3)))
    rw [sub_fn]
    exact hk)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    change Judges Γ _ (sub _ ((Expr.var 5).fn (.var 3)))
    rw [sub_fn]
    exact hh)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    change Judges Γ _ (sub _ ((Expr.var 2).fn (.var 1)))
    rw [sub_fn]
    exact hg)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    change Judges Γ _ (sub _ ((Expr.var 3).fn (.var 2)))
    rw [sub_fn]
    exact hf)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ hd
  refine @Transpose.extend _ _ _ _ .plain _ ?_ hc
  refine @Transpose.extend _ _ _ _ .plain _ ?_ hb
  refine @Transpose.extend _ _ _ _ .plain _ ?_ ha
  intro i t ρ e
  cases e.1

end RSTT.FlatParameters.Derivation.GlueSquares
