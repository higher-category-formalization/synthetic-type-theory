import FlatParameters.Diagram38FibersOver

/-! Postcompose a map with an equivalence. The specified target point may vary by a path. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Fibers
open TT
open LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

variable {Γ : Env} {a b c f g k t e y : Expr} {i j l : Nat}

def postAt (i j l : Nat) (a b c f g t y z r : Expr) :=
  let u := Equiv.identity i a
  let p := Expr.bind .lam a (.one .refl (twice (g.wk 0) (f.wk 0) (.var 0)))
  FiberComparison.comparison i j i l a b a c f (after a g f) (.one .fst u) g
    (.one .snd u) t p y z r

section
variable (ha : Judges Γ a (.univ i)) (hb : Judges Γ b (.univ j))
    (hc : Judges Γ c (.univ l)) (hf : Judges Γ f (a.fn b)) (hg : Judges Γ g (b.fn c))
    (ht : Judges Γ t (invertible b c g)) (hy : Judges Γ y b)
include ha hb hc hf hg ht hy

theorem postAlong {z r : Expr} (hz : Judges Γ z c)
    (hr : Judges Γ r (.two .ident (.two .app g y) z)) :
    Judges Γ (postAt i j l a b c f g t y z r) (equivType (fiber a f y) (fiber a (after a g f) z)) := by
  have hi := Equiv.identityTyped ha
  have hk := hi.fst
  have v := ha.after hg hf
  have h := (hg.wkFn a).applyFn ((hf.wkFn a).applyFn .here)
  have d := Judges.ident (hc.wk a) ((v.wkFn a).applyFn ((hk.wkFn a).applyFn .here)) h
  have p : Conv (twice ((after a g f).wk 0) ((Expr.one .fst (Equiv.identity i a)).wk 0) (.var 0))
      (twice (g.wk 0) (f.wk 0) (.var 0)) := by
    rw [wk_after]
    exact .trans (.two (.refl _) (.trans (.two .fst (.refl _)) .beta)) (afterBeta _ _ _ _)
  have u := Judges.lam ha ((Judges.refl h).conv d (.two p.symm (.refl _)))
  exact FiberComparison.comparisonTyped ha hb ha hc hf v hk hg (equivProof hi) ht u hy hz hr

theorem postTyped :
    Judges Γ (postAt i j l a b c f g t y (.two .app g y) (.one .refl (.two .app g y)))
      (equivType (fiber a f y) (fiber a (after a g f) (.two .app g y))) :=
  postAlong ha hb hc hf hg ht hy (hg.applyFn hy) (.refl (hg.applyFn hy))

end
end RSTT.FlatParameters.Derivation.Diagram38.Fibers
