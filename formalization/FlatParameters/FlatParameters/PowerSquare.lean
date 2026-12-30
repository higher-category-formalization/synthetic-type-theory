import FlatParameters.PowerPrinciple

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace PowerTransfer
open Transpose TotalContraction

/-- Conversion after every substitution suffices for the open square. -/
def Strict (f h v w : Expr) :=
  ∀ (s : Sub) (z : Expr),
    Conv (twice (sub s h) (sub s v) z) (twice (sub s w) (sub s f) z)

theorem powerBeta (a c h v z : Expr) :
    Conv (twice (powMap c h) (powMap a v) z)
      (.bind .lam (.basic .interval) (twice (h.wk 0) (v.wk 0) (Display.eval z))) := by
  apply Conv.trans (powBeta _ _ _)
  unfold after
  rw [Expr.wk, wk_powMap]
  apply Conv.bind (.refl _)
  exact .two (.refl _) (.trans (.two (powBeta _ _ _) (.refl _)) (afterBeta _ _ _ _))

variable {a b c d f h v w : Expr}

theorem Strict.weaken (s : Strict f h v w) :
    Strict (f.wk 0) (h.wk 0) (v.wk 0) (w.wk 0) := by
  intro r z
  simp only [wk_subst,sub_sub]
  exact s _ _

theorem Strict.powered (s : Strict f h v w) (a b c : Expr) :
    Strict (powMap a f) (powMap c h) (powMap a v) (powMap b w) := by
  intro r z
  simp only [sub_powMap]
  refine .trans (powerBeta _ _ _ _ _) (.trans (.bind (.refl _) ?_) (powerBeta _ _ _ _ _).symm)
  simp only [wk_subst,sub_sub]
  exact s _ _

theorem Strict.witness {Γ : Env} {n : Nat} (s : Strict f h v w)
    (ha : Judges Γ a (.univ n)) (hd : Judges Γ d (.univ n))
    (hf : Judges Γ f (a.fn b)) (hh : Judges Γ h (c.fn d))
    (hv : Judges Γ v (a.fn c)) (hw : Judges Γ w (b.fn d)) :
    ∃ k, Judges Γ k (FiberComparison.commutes a f h v w) := by
  have l := (hh.wkFn a).applyFn ((hv.wkFn a).applyFn .here)
  have r := (hw.wkFn a).applyFn ((hf.wkFn a).applyFn .here)
  have u := s (Expr.var ∘ Nat.succ) (.var 0)
  simp only [← wk_subst] at u
  exact ⟨_, .lam ha ((Judges.refl l).conv (.ident (hd.wk a) l r) (.two (.refl _) u))⟩

end PowerTransfer
end RSTT.FlatParameters.Derivation
