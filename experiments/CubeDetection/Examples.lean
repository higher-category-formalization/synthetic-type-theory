import FlatParameters

namespace RSTT.FlatParameters.Detection.Examples
open TT LICS.Mode Transpose
variable {Γ : Env} {a b f e h p : Expr}

example (ha : Judges Γ a (.univ 0)) (hb : Judges Γ b (.univ 0))
    (hf : Judges Γ f (a.fn b)) (hh : Judges Γ h (full a b f)) :
    Judges Γ (fullPower a b f h) (full a.power b.power (powMap a f)) :=
  fullPowerTyped ha hb hf hh

example (ha : Judges (Γ.lock flat) a (.univ 0)) (hb : Judges (Γ.lock flat) b (.univ 0))
    (hf : Judges (Γ.lock flat) f (a.fn b)) (hh : Judges (Γ.lock flat) h (full a b f))
    (he : Judges (Γ.lock flat) e (embedding a b f)) (hp : Judges (Γ.lock flat) p (points a b f)) :
    Judges Γ (tests 2 a b f h e p)
      (invertible (.one .flat a.power.power) (.one .flat b.power.power)
        (.one .mapFlat (powMap a.power (powMap a f)))) :=
  testsTyped ha hb hf hh he hp 2

example (n : Nat) (ha : Judges (Γ.lock flat) a (.univ 0))
    (hb : Judges (Γ.lock flat) b (.univ 0)) (hf : Judges (Γ.lock flat) f (a.fn b))
    (hh : Judges (Γ.lock flat) h (full a b f)) (he : Judges (Γ.lock flat) e (embedding a b f))
    (hp : Judges (Γ.lock flat) p (points a b f)) :
    Judges Γ (tests n a b f h e p)
      (invertible (.one .flat (cubes n a)) (.one .flat (cubes n b)) (.one .mapFlat (act n a f))) :=
  testsTyped ha hb hf hh he hp n

end RSTT.FlatParameters.Detection.Examples

namespace RSTT.FlatParameters.Detection.Examples
open TT LICS.Mode
variable {Γ : Env} {b c d p e h t α z : Expr}

example (hb : Judges (Γ.lock flat) b (.univ 0)) (hp : Judges (Γ.lock flat) p (b.fn (.univ 0)))
    (hh : Judges (Γ.lock flat) h (Detection.closed b p))
    (he : Judges (Γ.lock flat) e (Test.pointwise b p))
    (ht : Judges (Γ.lock flat) t (support b p)) :
    (∀ n, Judges Γ (projectionTests n b p h e t) (projectionTest n b p)) ∧
    Judges Γ (continueWith 0 b p)
      ((invertible (Display.total b p) b (Display.fst b p)).fn (Ext.pi b p)) :=
  reduction hb hp hh he ht

open Walking

example (hc : Judges (Γ.lock flat) c (.univ 0)) (hd : Judges (Γ.lock flat) d (.univ 0))
    (hα : Judges (Γ.lock flat) α (c.fn d).power) (hz : Judges Γ z (total object c d edge α)) :
    Judges Γ (evaluateAll object c d edge α z) (flatComponents object c d edge α) :=
  evaluateEdge hc hd hα hz

example (hc : Judges (Γ.lock flat) c (.univ 0)) (hd : Judges (Γ.lock flat) d (.univ 0))
    (hα : Judges (Γ.lock flat) α (c.fn d).power)
    (hh : Judges (Γ.lock flat) h (mapFull object d edge))
    (he : Judges (Γ.lock flat) e (mapEmbedding object d edge))
    (ht : Judges (Γ.lock flat) t (flatComponents object c d edge α)) :
    (∀ n, Judges Γ (Walking.tests n object c d edge α h e t) (Walking.test n object c d edge α)) ∧
    Judges Γ (finish object c d edge α)
      ((required object c d edge α).fn (total object c d edge α)) :=
  lemma12Reduction hc hd hα hh he ht

end RSTT.FlatParameters.Detection.Examples
