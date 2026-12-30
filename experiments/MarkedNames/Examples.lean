import FlatParameters.MarkedNames
import FlatParameters.TestFlat

open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT Products LICS.Mode
namespace CheckMarkedNames
open RelativeGluing (Map)
open GlueLift (Preserves)

variable {Γ : Env} {n : Nat} {x a b f u v p q z : Expr}

example (hx : Judges Γ x (.univ 0))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hf : Judges Γ f (Map x a b))
    (hp : Judges Γ p (Preserves x a b f)) (hq : Judges Γ q (Preserves x a b f)) :
    ∃ k, Judges Γ k (.two .ident p q) :=
  ⟨_,Test.applyProp (MarkedNames.preservesTyped (Nat.zero_le 1) hx ha hb hf) hp hq⟩

example (hn : n ≤ 1) (hx : Judges Γ x (.univ n))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
    (hf : Judges Γ f (Map x a b))
    (hu : Judges Γ u (Categories.names x a)) (hv : Judges Γ v (Categories.names x b))
    (hp : Judges Γ p (Preserves x a b f))
    (hz : Judges Γ z (pairOf (Categories.names x a)
      (pairOf (Categories.names x b) (Preserves x a b f)))) :
    ∃ k, Judges Γ k (.two .ident (MarkedNames.pack x a b f u v p) z) := by
  have r := MarkedNames.packTyped hn hx ha hb hf hu hv hp
  exact ⟨_,Test.applyProp (MarkedNames.uniqueTyped hn hx ha hb hf) r hz⟩

example (hx : Judges (Γ.lock flat) x (.univ 1))
    (ha : Judges (Γ.lock flat) a (x.fn (.univ 0)))
    (hb : Judges (Γ.lock flat) b (x.fn (.univ 0)))
    (hf : Judges (Γ.lock flat) f (Map x a b)) :
    ∃ k, Judges Γ k (Test.prop (.one .flat (MarkedNames.data x a b f))) :=
  ⟨_, Test.flatProp (MarkedNames.dataTyped (Nat.le_refl 1) hx ha hb hf)
    (MarkedNames.uniqueTyped (Nat.le_refl 1) hx ha hb hf)⟩

end CheckMarkedNames
