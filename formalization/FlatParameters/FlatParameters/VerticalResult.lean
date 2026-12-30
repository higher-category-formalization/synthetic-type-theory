import FlatParameters.VerticalPoint
import FlatParameters.MarkedGluing

/-! Transport at an arbitrary point of an open graph. -/
namespace RSTT.FlatParameters.Derivation.VerticalTransport
open TT
open RelativeGluing (Product Map Glue)
variable {Γ : Env} {x f g h u v t p z : Expr}

theorem action
    (hc : Judges Γ p (GluingHorn.LocalCut.localUnary 0))
    (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (hu : Judges Γ u (Categories.four x f)) (hv : Judges Γ v (Categories.four x g))
    (ht : Judges Γ t (GlueLift.Preserves x f g h)) (hz : Judges Γ z x) :
    ∃ r k, Judges Γ r (Categories.four (Product x) (Glue x f g h)) ∧
      Judges Γ k (.two .ident (travel x f g h (liftsOf r) z) (.two .app h z)) := by
  obtain ⟨_,_,a,b⟩ := corollary (MarkedRows.lineLiftOfLocal hc) (MarkedRows.linePreservesOfLocal hc) hc hx hf hg hh hu hv ht
  exact ⟨_,_,a,VerticalTransport.atPoint b hz⟩

theorem byDescent (sep : Detection.SeparatesAt 1 (fun Δ a => ∃ k, Judges Δ k a))
    (c : Probes.Comparison.Units Γ) (b : Probes.Descent.checks c)
    (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (hu : Judges Γ u (Categories.four x f)) (hv : Judges Γ v (Categories.four x g))
    (ht : Judges Γ t (GlueLift.Preserves x f g h)) :
    ∃ r k, Judges Γ r (Categories.four (Product x) (Glue x f g h)) ∧
      Judges Γ k (commuting x f g h (liftsOf r)) := by
  obtain ⟨_,hc⟩ := Probes.Descent.locality sep c b
  exact corollary (MarkedRows.lineLiftOfLocal hc) (MarkedRows.linePreservesOfLocal hc) hc
    hx hf hg hh hu hv ht

end RSTT.FlatParameters.Derivation.VerticalTransport
