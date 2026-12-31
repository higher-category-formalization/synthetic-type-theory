import FlatParameters.Directed38Stable
import FlatParameters.Diagram38Separate
import FlatParameters.HomLocality
import FlatParameters.CatSmallPaths

/-! A Segal witness for the category universe suffices to discharge the
remaining interval-locality premise for either version of the boxed
comparison. The witness is explicit to avoid assuming Lemma 41. -/
namespace RSTT.FlatParameters.Derivation.Directed38
open TT
open GluingHorn.LocalCut (localUnary)
open TotalContraction (Detects)
open HomLocality (catSmallOp catSmallPaths jointOp)
set_option maxRecDepth 35000
set_option maxHeartbeats 5900000

variable {Γ : Env} {a b c e s : Expr}

theorem stableOfSegal (hs : Judges Γ s (Horn.segalType TT.cat))
    (ha : Judges Γ a TT.cat) (hb : Judges Γ b TT.cat) :
    Judges Γ (jointOp 1 TT.cat catSmallOp s a b) (stability a b) := by
  have k := HomLocality.jointTyped (.inr rfl) (Categories.categoryTyped Γ)
    (catSmallPaths Γ) hs ha hb
  rw [Diagram38.Projection.jointCat] at k
  exact k

theorem ofSegal (hc : Judges (Γ.lock .flat) c (localUnary 0))
    (a4 : Judges (Γ.lock .flat) e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ z => ∃ k, Judges Δ k z))
    (ha : Judges (Γ.lock .flat) a TT.cat) (hb : Judges (Γ.lock .flat) b TT.cat)
    (hs : Judges Γ s (Horn.segalType TT.cat)) :
    ∃ k, Judges Γ k (result a b) :=
  ofLocality hc a4 a5 a6 ha hb (stableOfSegal hs ha.fromLock hb.fromLock)

theorem byDescent (a4 : Judges (Γ.lock .flat) e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ z => ∃ k, Judges Δ k z))
    (u : Probes.Comparison.Units (Γ.lock .flat)) (bnd : Probes.Descent.checks u)
    (ha : Judges (Γ.lock .flat) a TT.cat) (hb : Judges (Γ.lock .flat) b TT.cat)
    (hs : Judges Γ s (Horn.segalType TT.cat)) :
    ∃ k, Judges Γ k (result a b) :=
  byDescentOfStable a4 a5 a6 u bnd ha hb (stableOfSegal hs ha.fromLock hb.fromLock)

end RSTT.FlatParameters.Derivation.Directed38
