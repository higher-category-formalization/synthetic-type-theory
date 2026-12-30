import FlatParameters.MarkedApplication
import FlatParameters.CocartRestriction

/-! Restriction of all four tests, including the chosen lifts. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT Transpose
open RelativeGluing (Map Product Glue productTyped makePair)
set_option maxRecDepth 28000
set_option maxHeartbeats 2600000
variable {Γ : Env} {i j : Nat} {x y a p g f h u : Expr}

theorem reindexTest (n : Nat)
    (hx : Judges Γ x (.univ 1)) (hy : Judges Γ y (.univ 1))
    (hp : Judges Γ p ((cubes n a).fn (.univ j)))
    (hg : Judges Γ g (x.fn a)) (hf : Judges Γ f (y.fn x)) (hh : Judges Γ h (y.fn a))
    (c : Conv h (after y g f)) (hu : Judges Γ u (tested n x p g)) :
    Judges Γ (Cocart.restrict n y f u) (tested n y p h) :=
  (Cocart.restrictTyped n hy hx hf hg hp hu).conv (testedTyped n hy hp hh)
    (.bind (.refl _) (.two (.refl _) (.two (convWk (Cocart.congrAct n y c.symm)) (.refl _))))

theorem reindexFour (hx : Judges Γ x (.univ 1)) (hy : Judges Γ y (.univ 1))
    (hg : Judges Γ g (x.fn (.univ 0))) (hf : Judges Γ f (y.fn x)) (hh : Judges Γ h (y.fn (.univ 0)))
    (c : Conv h (after y g f)) (hu : Judges Γ u (Categories.four x g)) :
    ∃ z, Judges Γ z (Categories.four y h) := by
  have k := Categories.tailTyped hu
  have e := Categories.tailTyped k
  have s := reindexTest 0 hx hy (Categories.simplicialTyped Γ) hg hf hh c hu.fst
  have r := reindexTest 0 hx hy (Categories.rezkTyped Γ) hg hf hh c k.fst
  have b := reindexTest 2 hx hy (Categories.squareTyped Γ) hg hf hh c e.fst
  have l := reindexTest 1 hx hy (Categories.liftsTyped Γ) hg hf hh c (Categories.tailTyped e)
  exact ⟨_,makePair (Categories.fourTyped hy hh) s (makePair (Categories.dataTyped hy hh) r
    (makePair (Categories.diagramsTyped hy hh) b l))⟩

def baseProjection (x : Expr) := Expr.bind .lam (Product x) (.one .fst (.var 0))

theorem pulledFour (hx : Judges Γ x (.univ 1))
    (hg : Judges Γ g (x.fn (.univ 0))) (hu : Judges Γ u (Categories.four x g)) :
    ∃ z, Judges Γ z (Categories.four (Product x) (pulled x g)) := by
  have a : Judges Γ (baseProjection x) ((Product x).fn x) :=
    .lam (productTyped hx) (fstPoint Γ x).fst
  refine reindexFour hx (productTyped hx) hg a (pulledTyped hx hg) ?_ hu
  exact .symm (.bind (.refl _) (.two (.refl _) .beta))

theorem projectionMorphism {l p v w t : Expr}
    (hl : Judges Γ l (liftRule 0)) (hp : Judges Γ p (preservesRule 0))
    (hc : Judges Γ v (GluingHorn.LocalCut.localUnary 0))
    (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (hu : Judges Γ u (Categories.four x f)) (hw : Judges Γ w (Categories.four x g))
    (ht : Judges Γ t (GlueLift.Preserves x f g h)) :
    ∃ r s k, Judges Γ r (Categories.four (Product x) (Glue x f g h)) ∧
      Judges Γ s (Categories.four (Product x) (pulled x g)) ∧
      Judges Γ (project x f g h) (Map (Product x) (Glue x f g h) (pulled x g)) ∧
      Judges Γ k (GlueLift.Preserves (Product x) (Glue x f g h) (pulled x g) (project x f g h)) := by
  obtain ⟨⟨_,d⟩,⟨_,e⟩⟩ := throughGraph hl hp hc hx hf hg hh hu hw ht
  obtain ⟨_,a⟩ := pulledFour hx hg hw
  exact ⟨_,_,_,d,a,projectTyped hx hf hg hh,e⟩


end RSTT.FlatParameters.Derivation.MarkedRows
