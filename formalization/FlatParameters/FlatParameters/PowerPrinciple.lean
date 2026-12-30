import FlatParameters.PowerInverse

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace PowerTransfer
open Transpose TotalContraction

def premise (a b f : Expr) :=
  (invertible a b f).fn (invertible a.power b.power (powMap a f))
def maps (a b : Expr) := Expr.bind .pi (a.fn b) (premise (a.wk 0) (b.wk 0) (.var 0))
def target (n : Nat) (a : Expr) := Expr.bind .pi (.univ n) (maps (a.wk 0) (.var 0))

theorem sub_premise (s : Sub) (a b f : Expr) :
    sub s (premise a b f) = premise (sub s a) (sub s b) (sub s f) := by
  simp only [premise,sub_fn,sub_invertible,sub_powMap,Expr.power,sub]
theorem sub_maps (s : Sub) (a b : Expr) :
    sub s (maps a b) = maps (sub s a) (sub s b) := by
  simp only [maps,sub,sub_premise,sub_fn,sub_wk]; rfl
theorem sub_target (s : Sub) (n : Nat) (a : Expr) :
    sub s (target n a) = target n (sub s a) := by
  simp only [target,sub,sub_maps,sub_wk]; rfl

variable {Γ : Env} {n : Nat} {a b f p : Expr}
theorem power (hn : n ≤ 1) (ha : Judges Γ a (.univ n)) (hb : Judges Γ b (.univ n))
    (hf : Judges Γ f (a.fn b)) (hp : Judges Γ p (invertible a b f)) :
    ∃ k, Judges Γ k (invertible a.power b.power (powMap a f)) := by
  have j : Judges Γ (.two .app (liftRule n) (.basic .interval))
      (.bind .pi (.univ n) (target n (.var 0))) :=
    (liftRuleTyped Γ n hn).app (.basic .interval)
  have g := j.app ha
  rw [← sub_replace,sub_target] at g
  change Judges Γ _ (target n a) at g
  have h := g.app hb
  rw [← sub_replace,sub_maps,GlueLift.cancel] at h
  change Judges Γ _ (maps a b) at h
  have l := h.app hf
  rw [← sub_replace,sub_premise,GlueLift.cancel,GlueLift.cancel] at l
  exact ⟨_,l.applyFn hp⟩

end PowerTransfer
end RSTT.FlatParameters.Derivation
