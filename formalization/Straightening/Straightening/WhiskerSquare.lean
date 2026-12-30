import Straightening.NaturalSquares

/-! # Whiskering as composition of marked families -/

open CategoryTheory MonoidalCategory HigherToposTheory HigherToposTheory.MarkedSSet
noncomputable section
universe u

namespace RSTT.Grothendieck.Straightening

attribute [local instance] sharpSliceOrdinaryEnrichment

variable {T : SSet.{u}}

set_option backward.isDefEq.respectTransparency false

-- Unfold the structure fields before applying the sharp mapping-space identities.
private theorem comp_eq :
    eComp SSet.{u} (C := MarkedSSetOver T) = @sharpMapOverComp T := by rfl

private theorem equiv_eq {L M : MarkedSSetOver T} :
    eHomEquiv SSet.{u} (X := L) (Y := M) = sharpMapOverUnitEquiv L M := by rfl

private theorem post (L : MarkedSSetOver T) {M N : MarkedSSetOver T} (g : M ⟶ N) :
    eHomWhiskerLeft SSet.{u} L g = MarkedSSet.sharpMapOverPostcomp L g := by
  rw [eHomWhiskerLeft, comp_eq, equiv_eq]
  exact sharpSliceEnrichment_whiskerLeft L g

private theorem pre {L L' : MarkedSSetOver T} (f : L ⟶ L') (N : MarkedSSetOver T) :
    eHomWhiskerRight SSet.{u} f N = sharpMapOverPrecomp f N := by
  rw [eHomWhiskerRight, comp_eq, equiv_eq]
  exact sharpSliceEnrichment_whiskerRight f N

/-- Recover a square of enriched maps from a square on the marked evaluations. -/
theorem NaturalSquares.whisker_square {K : SSet.{u}} {L L' M M' : MarkedSSetOver T}
    (f : L ⟶ L') (g : M ⟶ M') (a : K ⟶ (sharpMapOver L M : SSet.{u}))
    (b : K ⟶ (sharpMapOver L' M' : SSet.{u}))
    (h : (sharpMapOverEquiv K L M a).1 ≫ g.left =
      sharp.obj K ◁ f.left ≫ (sharpMapOverEquiv K L' M' b).1) :
    a ≫ eHomWhiskerLeft SSet.{u} L g = b ≫ eHomWhiskerRight SSet.{u} f M' := by
  rw [post, pre]
  exact NaturalSquares.sharp_square f g a b h

end RSTT.Grothendieck.Straightening
