import FlatParameters.NamedDua

/-! Corollary 38, passage from the flat classification of arrows to
the ordinary hom type. The only application of A5 in the passage is
to the hom type. The type of functions on the right stays flat. -/
namespace RSTT.FlatParameters.Derivation.Directed38
open TT
open Diagram38.Projection (Hom homTyped)
open SingletonMap (functors functorsTyped)
open TotalContraction (Detects stable extract)
open GluingHorn.LocalCut (localUnary)
set_option maxRecDepth 35000
set_option maxHeartbeats 5900000

def stability (a b : Expr) := invertible (Hom a b) (Hom a b).power (stable (Hom a b))
def result (a b : Expr) := equivType (Hom a b) (.one .flat (functors a b))

variable {Γ : Env} {a b c e s t : Expr}

/-- Invert the counit on Hom and precompose the boxed comparison. -/
theorem ofStable (a5 : Detects 1) (ha : Judges (Γ.lock .flat) a TT.cat)
    (hb : Judges (Γ.lock .flat) b TT.cat) (hs : Judges Γ s (stability a b))
    (ht : Judges Γ t (NamedArrows.result a b)) :
    ∃ k, Judges Γ k (result a b) := by
  have h := homTyped ha hb
  obtain ⟨_,p⟩ := a5 h hs
  have q : Judges Γ (extract (Hom a b)) ((Expr.one .flat (Hom a b)).fn (Hom a b)) :=
    .lam (.flat h) (.out .here)
  have i := Equiv.symmTyped (.flat h) h.fromLock (packEquiv (.flat h) h.fromLock q p)
  exact ⟨_,Equiv.composeTyped h.fromLock (.flat h) (.flat (functorsTyped ha hb)) i ht⟩

theorem ofLocality (hc : Judges (Γ.lock .flat) c (localUnary 0))
    (a4 : Judges (Γ.lock .flat) e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ z => ∃ k, Judges Δ k z))
    (ha : Judges (Γ.lock .flat) a TT.cat) (hb : Judges (Γ.lock .flat) b TT.cat)
    (hs : Judges Γ s (stability a b)) :
    ∃ k, Judges Γ k (result a b) := by
  obtain ⟨_,t⟩ := NamedArrows.boxed hc a4 a5 a6 ha hb
  exact ofStable a5 ha hb hs t

theorem byDescentOfStable (a4 : Judges (Γ.lock .flat) e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ z => ∃ k, Judges Δ k z))
    (u : Probes.Comparison.Units (Γ.lock .flat)) (bnd : Probes.Descent.checks u)
    (ha : Judges (Γ.lock .flat) a TT.cat) (hb : Judges (Γ.lock .flat) b TT.cat)
    (hs : Judges Γ s (stability a b)) :
    ∃ k, Judges Γ k (result a b) := by
  obtain ⟨_,t⟩ := NamedArrows.byDescent a4 a5 a6 u bnd ha hb
  exact ofStable a5 ha hb hs t

end RSTT.FlatParameters.Derivation.Directed38
