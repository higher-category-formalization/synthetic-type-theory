import FlatParameters.VerticalPoint

/-! Transport at an arbitrary point of an open graph. -/
namespace RSTT.FlatParameters.Derivation.VerticalClient
open TT VerticalTransport
open RelativeGluing (Product Map Glue)
variable {Γ : Env} {x f g h u v t p l j z : Expr}

example (hl : Judges Γ l (MarkedRows.liftRule 0)) (hj : Judges Γ j (MarkedRows.preservesRule 0))
    (hc : Judges Γ p (GluingHorn.LocalCut.localUnary 0))
    (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (hu : Judges Γ u (Categories.four x f)) (hv : Judges Γ v (Categories.four x g))
    (ht : Judges Γ t (GlueLift.Preserves x f g h)) (hz : Judges Γ z x) :
    ∃ r k, Judges Γ r (Categories.four (Product x) (Glue x f g h)) ∧
      Judges Γ k (.two .ident (travel x f g h (liftsOf r) z) (.two .app h z)) := by
  obtain ⟨_,_,a,b⟩ := corollary hl hj hc hx hf hg hh hu hv ht
  exact ⟨_,_,a,VerticalTransport.atPoint b hz⟩

end RSTT.FlatParameters.Derivation.VerticalClient
