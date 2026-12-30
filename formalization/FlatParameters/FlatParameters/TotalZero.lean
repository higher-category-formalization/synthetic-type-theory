import FlatParameters.TotalApply

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace TotalContraction
open RelativeGluing (Map sub_Map mapping)
open GlueLift (applyGraph arrows atBase atSource atTarget atMap)

variable {Γ : Env} {n : Nat} {x a b f u : Expr}
variable (hn : n ≤ 1) (hx : Judges (Γ.lock .flat) x (.univ n))
  (ha : Judges (Γ.lock .flat) a (x.fn (.univ 0)))
  (hb : Judges (Γ.lock .flat) b (x.fn (.univ 0)))
  (hf : Judges (Γ.lock .flat) f (Map x a b))
  (hu : Judges Γ u (pointwise x a b f))
include hn hx ha hb hf hu

theorem overPoints : ∃ k, Judges Γ k
    (onFlat (Display.total x a) (Display.total x b) (projection x a b f)) := by
  let w := Display.total x b
  have hw := Display.totalTyped hx hb
  have z : Judges ((Γ.snoc .flat w).lock .flat) (.var 0)
      (Display.total (x.wk 0) (b.wk 0)) := by
    rw [← Display.wk_total]; exact .top (LICS.Mode.bottom _)
  have l := ha.lockFn w .flat
  have r := hb.lockFn w .flat
  have j := weakenMap hf w
  have p := specialize l r j (weakenPointwise hu w) z.fst
  obtain ⟨k,hk⟩ := transfer hn (hx.wkLock w .flat).fromLock l.fromLock r.fromLock j.fromLock
    z.fromLock p
  have m := contractionTyped (Detection.fiberAtTop (Display.totalTyped hx ha) hw
    (projectionTyped hx ha hb hf))
  refine ⟨_,FlatPi.lamTyped hw m (t:=k) ?_⟩
  simp only [wk_subst,Display.sub_total,sub_projection] at hk ⊢
  exact hk

theorem zeroTest (detect : Detects n) : ∃ k, Judges Γ k
    (Detection.test 0 (Display.total x a) (Display.total x b) (projection x a b f)) := by
  obtain ⟨_,w⟩ := overPoints hn hx ha hb hf hu
  exact zero (a:=Display.total x a) (b:=Display.total x b) hn detect (by simpa only [Nat.max_zero] using Display.totalTyped hx ha)
    (by simpa only [Nat.max_zero] using Display.totalTyped hx hb)
    (projectionTyped hx ha hb hf) w

end TotalContraction
end RSTT.FlatParameters.Derivation
