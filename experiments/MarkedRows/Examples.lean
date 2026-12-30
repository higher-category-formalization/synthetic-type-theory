import FlatParameters.MarkedGluing

namespace RSTT.FlatParameters.MarkedGluingExamples
open TT Derivation
open Derivation.GlueLift (Preserves)
open Derivation.RelativeGluing (Map Product Glue)
set_option maxRecDepth 35000
set_option maxHeartbeats 6100000

variable {Γ : Env} {x f g h v u w t : Expr}

example (hc : Judges Γ v (GluingHorn.LocalCut.localUnary 0))
    (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (hu : Judges Γ u (Categories.four x f)) (hw : Judges Γ w (Categories.four x g))
    (ht : Judges Γ t (Preserves x f g h)) :
    (∃ z, Judges Γ z (Categories.coherent (Product x) (Glue x f g h))) ∧
    (Judges Γ (MarkedRows.project x f g h)
      (Map (Product x) (Glue x f g h) (MarkedRows.pulled x g)) ∧
    (∃ k, Judges Γ k (Preserves (Product x) (Glue x f g h)
      (MarkedRows.pulled x g) (MarkedRows.project x f g h)))) := by
  obtain ⟨⟨_,a⟩,b⟩ := MarkedRows.classified hc hx hf hg hh hu hw ht
  exact ⟨⟨_,Categories.tailTyped (Categories.tailTyped (Categories.tailTyped a))⟩,
    MarkedRows.projectTyped hx hf hg hh,b⟩

example (sep : Detection.SeparatesAt 1 (fun Δ a => ∃ k, Judges Δ k a))
    (c : Probes.Comparison.Units Γ) (b : Probes.Descent.checks c) :
    ∃ z, Judges Γ z (Categories.four (Product TT.cat)
      (Glue TT.cat TT.objects TT.objects GlueLift.identity)) :=
  (MarkedRows.onDecoder sep c b).1

example (hc : Judges Γ v (GluingHorn.LocalCut.localUnary 0)) :
    Judges Γ (MarkedRows.edgeOp v) (MarkedRows.compatibleEdges TT.Form.I TT.Form.lo
      Promotion.DiagramTest.P GluingHorn.simpleCode 0) :=
  MarkedRows.edgeTyped hc

end RSTT.FlatParameters.MarkedGluingExamples
