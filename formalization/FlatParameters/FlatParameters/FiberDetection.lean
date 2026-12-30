import FlatParameters.LineInput

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace LineInduction
open TotalContraction
open PowerSplit (lines send sub_lines sub_send)
open RelativeGluing (Map sub_Map)
open GlueLift (arrows applyGraph atBase atTarget)

/-- LICS Lemma 34 as an admissible rule. The map is available under
the flat lock, as required by the separation axiom. The two tests,
the preservation witness and the proof on flat points are ordinary.
Pointwise simpliciality and categoricality of the base are unused. -/
theorem lemma34 {Γ : Env} {n : Nat} {x a b f u v h : Expr}
    (hn : n ≤ 1) (hx : Judges (Γ.lock .flat) x (.univ n))
    (ha : Judges (Γ.lock .flat) a (x.fn (.univ 0)))
    (hb : Judges (Γ.lock .flat) b (x.fn (.univ 0)))
    (hf : Judges (Γ.lock .flat) f (Map x a b))
    (hu : Judges Γ u (Categories.dataOf x a)) (hv : Judges Γ v (Categories.dataOf x b))
    (hh : Judges Γ h (GlueLift.Preserves x a b f))
    (a5 : Detects n) (a6 : Detection.SeparatesAt n (fun Δ z => ∃ k, Judges Δ k z)) :
    (∃ k, Judges Γ k (onTotal x a b f)) ↔ ∃ k, Judges Γ k (pointwise x a b f) := by
  constructor
  · rintro ⟨_,p⟩
    exact restrictPoints hn hx ha hb hf p
  · rintro ⟨_,p⟩
    obtain ⟨_,e⟩ := fromTests hn hx.fromLock ha.fromLock hb.fromLock hf.fromLock hu hv hh
    exact forward hn hx ha hb hf e p a5 a6

end LineInduction
end RSTT.FlatParameters.Derivation
