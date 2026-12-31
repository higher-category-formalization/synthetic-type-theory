import FlatParameters.Edge38Mono
import FlatParameters.Preserved38Images
import FlatParameters.Directed38Stable

/-! LICS Corollary 38. The parameterized cylinder comparison suffices
for the unboxed Hom. The Segal condition on Cat is not an input. -/
namespace RSTT.FlatParameters.Derivation.Directed38
open TT
open GluingHorn.LocalCut (localUnary)
open TotalContraction (Detects)
open Diagram38.Projection (Hom)
open SingletonMap (functors)
set_option maxRecDepth 32000
set_option maxHeartbeats 5600000

variable {Γ : Env} {a b c e : Expr}

/-- Endpoint data may be ordinary parameters for the locality argument. -/
theorem stableByTransport (hc : Judges (Γ.lock .flat) c (localUnary 0))
    (a4 : Judges (Γ.lock .flat) e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ z => ∃ k, Judges Δ k z))
    (ha : Judges Γ a TT.cat) (hb : Judges Γ b TT.cat) :
    ∃ k, Judges Γ k (stability a b) := by
  obtain ⟨_,h⟩ := Edge38.embedding hc a4 a5 a6
  exact Fiber38.ofImages h ha hb Preserved38.images

theorem dua (hc : Judges (Γ.lock .flat) c (localUnary 0))
    (a4 : Judges (Γ.lock .flat) e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ z => ∃ k, Judges Δ k z))
    (ha : Judges (Γ.lock .flat) a TT.cat) (hb : Judges (Γ.lock .flat) b TT.cat) :
    ∃ k, Judges Γ k (result a b) := by
  obtain ⟨_,s⟩ := stableByTransport hc a4 a5 a6 ha.fromLock hb.fromLock
  exact ofLocality hc a4 a5 a6 ha hb s

/-- Flat names, with a single box on the function type. -/
theorem corollary38 (a4 : Judges (Γ.lock .flat) e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ z => ∃ k, Judges Δ k z))
    (units : Probes.Comparison.Units (Γ.lock .flat)) (bnd : Probes.Descent.checks units)
    (ha : Judges (Γ.lock .flat) a TT.cat) (hb : Judges (Γ.lock .flat) b TT.cat) :
    ∃ k, Judges Γ k (equivType (Hom a b) (.one .flat (functors a b))) := by
  obtain ⟨_,h⟩ := Probes.Descent.locality a6 units bnd
  exact dua h a4 a5 a6 ha hb

end RSTT.FlatParameters.Derivation.Directed38
