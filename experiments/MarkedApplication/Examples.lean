import FlatParameters.MarkedApplication

/-! Use the first projection over a square and apply the marked gluing
construction under the cube detection and comparison hypotheses. -/
namespace RSTT.FlatParameters.Derivation.MarkedApplicationClient
open TT MarkedRows
open RelativeGluing (Map Product Glue)
open GlueLift (Preserves)

variable {Γ : Env} {x f g h l p u w t : Expr}

example (hf : Judges Γ f ((Form.I 0).fn (.univ 0))) (hg : Judges Γ g ((Form.I 0).fn (.univ 0)))
    (hh : Judges Γ h (Map (Form.I 0) f g)) :
    Judges Γ (MarkedRows.project (Form.I 0) f g h)
      (Map (Product (Form.I 0)) (Glue (Form.I 0) f g h) (pulled (Form.I 0) g)) :=
  MarkedRows.projectTyped (.basic .interval) hf hg hh

example (sep : Detection.SeparatesAt 1 (fun Δ x => ∃ t, Judges Δ t x))
    (c : Probes.Comparison.Units Γ) (b : Probes.Descent.checks c)
    (hl : Judges Γ l (liftRule 0)) (hp : Judges Γ p (preservesRule 0))
    (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (hu : Judges Γ u (Categories.four x f)) (hw : Judges Γ w (Categories.four x g))
    (ht : Judges Γ t (Preserves x f g h)) :
    ∃ z k, Judges Γ z (Categories.four (Product x) (Glue x f g h)) ∧
      Judges Γ (MarkedRows.project x f g h) (Map (Product x) (Glue x f g h) (pulled x g)) ∧
      Judges Γ k (Preserves (Product x) (Glue x f g h) (pulled x g) (MarkedRows.project x f g h)) := by
  obtain ⟨_,hc⟩ := Probes.Descent.locality sep c b
  obtain ⟨⟨_,a⟩,⟨_,j⟩⟩ := throughGraph hl hp hc hx hf hg hh hu hw ht
  exact ⟨_,_,a,MarkedRows.projectTyped hx hf hg hh,j⟩

end RSTT.FlatParameters.Derivation.MarkedApplicationClient
