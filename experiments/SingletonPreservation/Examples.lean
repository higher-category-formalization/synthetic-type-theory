import FlatParameters.SingletonMap

namespace RSTT.FlatParameters.SingletonExamples
open TT Derivation Diagram38
open Diagram38.Interval (X xTyped)
open RelativeGluing (Map)
open GluingHorn.LocalCut (localUnary)

variable {Γ : Env} {x c p a b h u v e : Expr}

-- Produce the selected lift comparison over a contractible base.
example (hx : Judges Γ x (.univ 1)) (hc : Judges Γ c x)
    (hp : Judges Γ p (SingletonMap.Base.walk x c))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hh : Judges Γ h (Map x a b))
    (hu : Judges Γ u (Categories.four x a)) (hv : Judges Γ v (Categories.four x b))
    (he : Judges Γ e (localUnary 0)) :
    ∃ k, Judges Γ k (GlueLift.Selected x a b h) := by
  obtain ⟨_,t⟩ := SingletonMap.automatic hx hc hp ha hb hh hu hv
  exact GlueLift.openSelection he hx ha hb hh hu hv t

-- Extend an ordinary map between named families to a named gluing.
example (ha : Judges (Γ.lock .flat) a (X.fn (.univ 0)))
    (hb : Judges (Γ.lock .flat) b (X.fn (.univ 0)))
    (hh : Judges (Γ.lock .flat) h (Map X a b))
    (hu : Judges (Γ.lock .flat) u (Categories.names X a))
    (hv : Judges (Γ.lock .flat) v (Categories.names X b))
    (he : Judges (Γ.lock .flat) e (localUnary 0)) :
    ∃ k z, Judges (Γ.lock .flat) k (Diagram38.target X) ∧
      Conv (.one .fst k) (Diagram38.R X a b h) ∧
      Judges (Γ.lock .flat) z (Reverse.named X k) := by
  obtain ⟨k,t,r⟩ := SingletonMap.present ha hb hh hu hv
  obtain ⟨z,s⟩ := Reverse.nameAt (xTyped _) t he
  exact ⟨k,z,t,r,s⟩
end RSTT.FlatParameters.SingletonExamples
