import FlatParameters.LineStageActual

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace LineInduction
open TotalContraction
open PowerSplit (lines send sub_lines sub_send)
open RelativeGluing (Map sub_Map)
open GlueLift (arrows applyGraph atBase atTarget)

variable {Γ : Env} {n : Nat} {x a b f u p : Expr}
variable (hn : n ≤ 1) (hx : Judges (Γ.lock .flat) x (.univ n))
  (ha : Judges (Γ.lock .flat) a (x.fn (.univ 0)))
  (hb : Judges (Γ.lock .flat) b (x.fn (.univ 0)))
  (hf : Judges (Γ.lock .flat) f (Map x a b))
  (hu : Judges Γ u (valid x a b f)) (hp : Judges Γ p (pointwise x a b f))
include hn hx ha hb hf hu hp

theorem everyCube (m : Nat) : ∃ k, Judges Γ k (PowerSplit.tested m x a b f) := by
  induction m generalizing x a b f u p with
  | zero => exact overPoints hn hx ha hb hf hp
  | succ m ih =>
    obtain ⟨_,c⟩ := carryData hn hx.fromLock ha.fromLock hb.fromLock hf.fromLock hu
    obtain ⟨_,e⟩ := endpointData hn hx.fromLock ha.fromLock hb.fromLock hf.fromLock hu
    obtain ⟨_,q⟩ := newPoints e hx ha hb hf hp
    obtain ⟨_,t⟩ := ih hx.power (PowerSplit.linesTyped hx ha) (PowerSplit.linesTyped hx hb)
      (PowerSplit.sendTyped hx ha hb hf) c q
    exact PowerSplit.step hn m hx ha hb hf t

theorem forward (a5 : Detects n)
    (a6 : Detection.SeparatesAt n (fun Δ z => ∃ k, Judges Δ k z)) :
    ∃ k, Judges Γ k (onTotal x a b f) := by
  have l := Display.totalTyped hx ha
  have r := Display.totalTyped hx hb
  rw [Nat.max_zero] at l r
  exact PowerTransfer.criterion hn a5 a6 l r (projectionTyped hx ha hb hf)
    (everyCube hn hx ha hb hf hu hp)

end LineInduction
end RSTT.FlatParameters.Derivation
