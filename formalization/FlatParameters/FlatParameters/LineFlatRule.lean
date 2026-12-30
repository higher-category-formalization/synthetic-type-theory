import FlatParameters.LineOpenData

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace LineInduction
open TotalContraction
open PowerSplit (lines send sub_lines sub_send)
open RelativeGluing (Map sub_Map)
open GlueLift (arrows applyGraph atBase atTarget)

variable {Γ : Env} {x a b f v p k : Expr}
theorem fromEnds (he : Judges Γ k (endsAt x a b f)) (hv : Judges (Γ.lock .flat) v x.power)
    (ha : Judges (Γ.lock .flat) a (x.fn (.univ 0)))
    (hb : Judges (Γ.lock .flat) b (x.fn (.univ 0)))
    (hf : Judges (Γ.lock .flat) f (Map x a b))
    (hp : Judges Γ p (pointwise x a b f)) :
    ∃ t, Judges Γ t (eachAt (lines x a) (lines x b) (send x a f) v) := by
  have l := TotalContraction.specialize ha hb hf hp (hv.applyFn (.basic .lo))
  have r := TotalContraction.specialize ha hb hf hp (hv.applyFn (.basic .hi))
  have m := he.app hv.fromLock
  simp only [face,testAt,eachAt,← sub_replace,sub_fn,sub_invertible,sub] at m
  simp only [sub_replace,Expr.sub_wk] at m
  exact ⟨_,(m.applyFn l).applyFn r⟩

theorem newPoints {n : Nat} (he : Judges Γ k (endsAt x a b f))
    (hx : Judges (Γ.lock .flat) x (.univ n))
    (ha : Judges (Γ.lock .flat) a (x.fn (.univ 0)))
    (hb : Judges (Γ.lock .flat) b (x.fn (.univ 0)))
    (hf : Judges (Γ.lock .flat) f (Map x a b))
    (hp : Judges Γ p (pointwise x a b f)) :
    ∃ t, Judges Γ t (pointwise x.power (lines x a) (lines x b) (send x a f)) := by
  let w := x.power
  have h := Detection.addFlat he w
  rw [wk_subst (endsAt ..),sub_endsAt,← wk_subst,← wk_subst,← wk_subst,← wk_subst] at h
  have v : Judges ((Γ.snoc .flat w).lock .flat) (.var 0) (x.wk 0).power := by
    rw [← wk_power]; exact .top (LICS.Mode.bottom _)
  obtain ⟨t,u⟩ := fromEnds h v (ha.lockFn w .flat) (hb.lockFn w .flat) (weakenMap hf w)
    (weakenPointwise hp w)
  have m := testAtTyped (PowerSplit.linesTyped hx ha) (PowerSplit.linesTyped hx hb)
    (PowerSplit.sendTyped hx ha hb hf)
  refine ⟨_, FlatPi.lamTyped (t:=t) hx.power m ?_⟩
  simp only [testAt,wk_subst,sub_lines,sub_send] at u ⊢
  exact u

end LineInduction
end RSTT.FlatParameters.Derivation
