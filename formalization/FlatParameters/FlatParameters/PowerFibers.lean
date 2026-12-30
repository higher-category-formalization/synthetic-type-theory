import FlatParameters.PowerSquare

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace PowerTransfer
open Transpose TotalContraction

variable {Γ : Env} {n : Nat} {a b c d f h v w p q t y : Expr}
theorem boxAt (ha : Judges (Γ.lock .flat) a (.univ n))
    (hb : Judges (Γ.lock .flat) b (.univ n)) (hf : Judges (Γ.lock .flat) f (a.fn b))
    (ht : Judges Γ t (onFlat a b f)) (hy : Judges (Γ.lock .flat) y b) :
    Judges Γ (FlatPi.app t y) (contraction (fiber a f y)) := by
  have h := FlatPi.appTyped (contractionTyped (Detection.fiberAtTop ha hb hf)) ht hy
  rw [← sub_replace,sub_contraction,sub_fiber,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk] at h
  exact h

section
variable (s : Strict f h v w)
  (ha : Judges (Γ.lock .flat) a (.univ n)) (hb : Judges (Γ.lock .flat) b (.univ n))
  (hc : Judges (Γ.lock .flat) c (.univ n)) (hd : Judges (Γ.lock .flat) d (.univ n))
  (hf : Judges (Γ.lock .flat) f (a.fn b)) (hh : Judges (Γ.lock .flat) h (c.fn d))
  (hv : Judges (Γ.lock .flat) v (a.fn c)) (hw : Judges (Γ.lock .flat) w (b.fn d))
  (hp : Judges Γ p (invertible a c v)) (hq : Judges Γ q (invertible b d w))
  (ht : Judges Γ t (onFlat c d h))
include s ha hb hc hd hf hh hv hw hp hq ht

theorem transferAt (hy : Judges (Γ.lock .flat) y b) :
    ∃ k, Judges Γ k (contraction (fiber a f y)) := by
  obtain ⟨_,u⟩ := s.witness ha.fromLock hd.fromLock hf.fromLock hh.fromLock hv.fromLock hw.fromLock
  have m := hw.applyFn hy
  have e := FiberComparison.comparisonTyped ha.fromLock hb.fromLock hc.fromLock hd.fromLock
    hf.fromLock hh.fromLock hv.fromLock hw.fromLock hp hq u hy.fromLock m.fromLock (.refl m.fromLock)
  have z := boxAt hc hd hh ht m
  have l := (fiberTyped ha hb hf hy).fromLock
  have r := (fiberTyped hc hd hh m).fromLock
  have i := Equiv.symmTyped l r e
  exact ⟨_, moveTyped r l i.fst (equivProof i) z⟩

omit s ha hb hc hd hf hh hv hw hp hq ht in
theorem extendInv (he : Judges Γ p (invertible a c v)) (z : Expr) :
    Judges (Γ.snoc .flat z) (p.wk 0) (invertible (a.wk 0) (c.wk 0) (v.wk 0)) := by
  rw [← wk_invertible]
  exact Detection.addFlat he z

theorem transfer : ∃ k, Judges Γ k (onFlat a b f) := by
  obtain ⟨_,r⟩ := transferAt s.weaken (ha.wkLock b .flat) (hb.wkLock b .flat)
    (hc.wkLock b .flat) (hd.wkLock b .flat) (hf.lockFn b .flat) (hh.lockFn b .flat)
    (hv.lockFn b .flat) (hw.lockFn b .flat) (extendInv hp b) (extendInv hq b)
    (lockWitness ht b .flat) (Judges.top (LICS.Mode.bottom _))
  exact ⟨_, FlatPi.lamTyped hb (contractionTyped (Detection.fiberAtTop ha hb hf)) r⟩
end

end PowerTransfer
end RSTT.FlatParameters.Derivation
