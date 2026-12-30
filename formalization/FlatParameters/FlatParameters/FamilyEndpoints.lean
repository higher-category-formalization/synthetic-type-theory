import FlatParameters.FamilyRecovery
import FlatParameters.FiberDetection
import FlatParameters.Glue36Flat

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace FamilyPaths
open TotalContraction
open RelativeGluing (Map sub_Map)
open GlueLift (arrows applyGraph atBase atTarget)




open RelativeGluing (Product productTyped)
open Glue36.A4 (axis pointwiseOfEnds)
open Categories (names dataOf)

variable {Γ : Env} {n : Nat} {x a b f u v h r s t lo hi : Expr}

/-- Relative endpoint criterion for a flat map on X × I. -/
theorem byEndpoints (hn : n ≤ 1)
    (hx : Judges (Γ.lock .flat) x (.univ n))
    (ha : Judges (Γ.lock .flat) a ((Product x).fn (.univ 0)))
    (hb : Judges (Γ.lock .flat) b ((Product x).fn (.univ 0)))
    (hf : Judges (Γ.lock .flat) f (Map (Product x) a b))
    (hu : Judges Γ u (dataOf (Product x) a)) (hv : Judges Γ v (dataOf (Product x) b))
    (hh : Judges Γ h (GlueLift.Preserves (Product x) a b f))
    (hl : Judges Γ lo (axis x a b f false)) (hi' : Judges Γ hi (axis x a b f true))
    (a4 : Judges Γ t (Glue36.A4.four 0)) (a5 : Detects n)
    (a6 : Detection.SeparatesAt n (fun Δ z => ∃ k, Judges Δ k z)) :
    ∃ e p, Judges Γ e (onTotal (Product x) a b f) ∧ Judges Γ p (.two .ident a b) := by
  have q := pointwiseOfEnds hn a4 hx ha hb hf hl hi'
  obtain ⟨e,he⟩ := (LineInduction.lemma34 hn (productTyped hx) ha hb hf hu hv hh a5 a6).mpr q
  obtain ⟨p,hp⟩ := paths hn (productTyped hx.fromLock) ha.fromLock hb.fromLock hf.fromLock he
  exact ⟨e,p,he,hp⟩

/-- Paths between flattened maps of codes, with both name witnesses
available in the locked context. Axiom 3 acts on the path of maps. -/
theorem flatCodes (hn : n ≤ 1)
    (hx : Judges (Γ.lock .flat) x (.univ n))
    (ha : Judges (Γ.lock .flat) a (x.fn (.univ 0)))
    (hb : Judges (Γ.lock .flat) b (x.fn (.univ 0)))
    (hr : Judges (Γ.lock .flat) r (names x a)) (hs : Judges (Γ.lock .flat) s (names x b))
    (hp : Judges (Γ.lock .flat) t (.two .ident a b)) :
    ∃ k, Judges Γ k (.two .ident (.one .introFlat (.one .fst r)) (.one .introFlat (.one .fst s))) := by
  obtain ⟨_,q⟩ := codes hn hx ha hb hr hs hp
  exact ⟨_,inverseAt (.flatId (hx.fn (Categories.categoryTyped _)) hr.fst hs.fst) (.introFlat q)⟩

theorem flatEndpoints (hn : n ≤ 1)
    (hx : Judges (Γ.lock .flat) x (.univ n))
    (ha : Judges (Γ.lock .flat) a ((Product x).fn (.univ 0)))
    (hb : Judges (Γ.lock .flat) b ((Product x).fn (.univ 0)))
    (hf : Judges (Γ.lock .flat) f (Map (Product x) a b))
    (hu : Judges (Γ.lock .flat) u (dataOf (Product x) a))
    (hv : Judges (Γ.lock .flat) v (dataOf (Product x) b))
    (hh : Judges (Γ.lock .flat) h (GlueLift.Preserves (Product x) a b f))
    (hl : Judges (Γ.lock .flat) lo (axis x a b f false))
    (hi' : Judges (Γ.lock .flat) hi (axis x a b f true))
    (hr : Judges (Γ.lock .flat) r (names (Product x) a))
    (hs : Judges (Γ.lock .flat) s (names (Product x) b))
    (a4 : Judges (Γ.lock .flat) t (Glue36.A4.four 0)) (a5 : Detects n)
    (a6 : Detection.SeparatesAt n (fun Δ z => ∃ k, Judges Δ k z)) :
    ∃ k, Judges Γ k (.two .ident (.one .introFlat (.one .fst r)) (.one .introFlat (.one .fst s))) := by
  obtain ⟨_,_,_,p⟩ := byEndpoints hn hx.again ha.again hb.again hf.again hu hv hh hl hi' a4 a5 a6
  exact flatCodes hn (productTyped hx) ha hb hr hs p

end FamilyPaths
end RSTT.FlatParameters.Derivation
