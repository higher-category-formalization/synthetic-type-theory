import FlatParameters.MarkedProjectType

/-! Glue a morphism of classified families and keep the actual first projection as a morphism. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open GlueLift (atLines decoratedOn projections ordinate bindTests markMap)
open RelativeGluing (atEach graph product family glued)
open GluingHorn (mapTo)
set_option maxRecDepth 32000
set_option maxHeartbeats 5900000


open RelativeGluing (Map Product Glue Tests productTyped glueTyped makePair)
open GlueLift (Preserves)
variable {Γ : Env} {x f g h l p v u w t : Expr}

theorem withCoherence (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hu : Judges Γ u (Tests x f)) (hv : Judges Γ v (Categories.coherent x f)) :
    ∃ z, Judges Γ z (Categories.four x f) := by
  have k := Categories.tailTyped hu
  obtain ⟨_,hi⟩ := RelativeGluing.restrictSquare hx hf (Categories.tailTyped k)
  exact ⟨_,makePair (Categories.fourTyped hx hf) hu.fst
    (makePair (Categories.dataTyped hx hf) k.fst (makePair (Categories.diagramsTyped hx hf) hi hv))⟩

theorem throughGraph (hl : Judges Γ l (liftRule 0)) (hp : Judges Γ p (preservesRule 0))
    (hc : Judges Γ v (GluingHorn.LocalCut.localUnary 0))
    (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (hu : Judges Γ u (Categories.four x f)) (hw : Judges Γ w (Categories.four x g))
    (ht : Judges Γ t (Preserves x f g h)) :
    (∃ z, Judges Γ z (Categories.four (Product x) (Glue x f g h))) ∧
    (∃ k, Judges Γ k (Preserves (Product x) (Glue x f g h) (pulled x g) (project x f g h))) := by
  obtain ⟨_,a⟩ := RelativeGluing.forgetLifts hx hf hu
  obtain ⟨_,b⟩ := RelativeGluing.forgetLifts hx hg hw
  obtain ⟨_,r⟩ := RelativeGluing.applyTo (RelativeGluing.large hc) hx hf hg hh a b
  obtain ⟨_,hz⟩ := GlueLift.openSelection hc hx hf hg hh hu hw ht
  obtain ⟨_,k⟩ := coherentOpen hl hx hf hg hh hu.fst hw.fst hz
  exact ⟨withCoherence (productTyped hx) (glueTyped hx hf hg hh) r k,
    preservesOpen hp hx hf hg hh hu.fst hw.fst hz r⟩


end RSTT.FlatParameters.Derivation.MarkedRows
