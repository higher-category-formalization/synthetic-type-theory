import FlatParameters.VerticalSquare

/-! Apply the endpoint comparisons to the actual projection of the glued family. -/
namespace RSTT.FlatParameters.Derivation.VerticalTransport
open TT TT.Form TT.Induction Disjunction
open GlueLift (atLines markMap mapType select pullBack)
open RelativeGluing (atEach graph product family glued)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000


open RelativeGluing (Map Product Glue)
open GlueLift (Preserves)
variable {Γ : Env} {x f g h u v t p l j r : Expr}

def liftsOf (r : Expr) := Expr.one .snd (.one .snd (.one .snd r))

theorem ofProjection (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (hv : Judges Γ v (Categories.four x g))
    (hr : Judges Γ r (Categories.four (Product x) (Glue x f g h)))
    (hp : Judges Γ p (Preserves (Product x) (Glue x f g h)
      (MarkedRows.pulled x g) (MarkedRows.project x f g h))) :
    ∃ k, Judges Γ k (commuting x f g h (liftsOf r)) := by
  obtain ⟨_,a⟩ := RelativeGluing.forgetLifts hx hg hv
  have b := Categories.tailTyped a
  have c := Realization.inferTyped hx hg (Categories.tailTyped b)
  exact vertical hx hf hg hh c b.fst
    (Categories.tailTyped (Categories.tailTyped (Categories.tailTyped hr))) hp

theorem corollary (hl : Judges Γ l (MarkedRows.liftRule 0)) (hj : Judges Γ j (MarkedRows.preservesRule 0))
    (hc : Judges Γ p (GluingHorn.LocalCut.localUnary 0))
    (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (hu : Judges Γ u (Categories.four x f)) (hv : Judges Γ v (Categories.four x g))
    (ht : Judges Γ t (Preserves x f g h)) :
    ∃ r k, Judges Γ r (Categories.four (Product x) (Glue x f g h)) ∧
      Judges Γ k (commuting x f g h (liftsOf r)) := by
  obtain ⟨_,_,_,a,_,_,b⟩ := MarkedRows.projectionMorphism hl hj hc hx hf hg hh hu hv ht
  obtain ⟨_,z⟩ := ofProjection hx hf hg hh hv a b
  exact ⟨_,_,a,z⟩

end RSTT.FlatParameters.Derivation.VerticalTransport
