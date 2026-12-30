import HornLifts

open CategoryTheory Limits SSet HigherToposTheory
open LeanFormalizations.CompleteSegalSpaces
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open RSTT.Grothendieck.HornLifts
open RSTT.Grothendieck.Dual
open scoped Simplicial

universe u
noncomputable section

variable {X Y S T : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}

/-- Use the two triangles over opposite degeneracies directly. -/
example {π : Y ⟶ Δ[1]} {a : Δ[1] ⟶ Y}
    (d : Input π a) (z : d.Pair) :
    d.pairs (d.pairs.symm z) = z ∧
      stdSimplex.δ 1 ≫ z.second = stdSimplex.δ 1 ≫ z.first.val :=
  ⟨Equiv.apply_symm_apply _ _, z.shared⟩

/-- Genuine cocartesian edges are obtained from one uniform choice. -/
example [InnerFibration p] (c : Coherent p) {e : Δ[1] ⟶ X} (h : LocalEdge p e) :
    IsCocartesianEdge p e ∧ RSTT.Grothendieck.Closed p :=
  ⟨global c h, closed c⟩

/-- Act on the witness space by an actual coherent nerve edge. -/
example (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)
    (e : CoherentNerveEdge (C := cocartCategory S) (naturalObject p hp) (naturalObject q hq))
    (r : Request (opFunctor.map p) T) :
    HasSimplicialHomotopyInverse ((edges hp hq e).action hp hq r) :=
  MapOver.action_equivalence _ _ _ _

/-- Recover the same choice, including its action on all families. -/
example (hp : IsCocartesianFibration p) (c : Coherent p) (r : Request (opFunctor.map p) T) :
    (((recover_choices hp).symm (recover_choices hp c)).choose r).hom = (c.choose r).hom := by
  rw [Equiv.symm_apply_apply]

/-- Reconstruct a marked inverse for the classified map, preserving its forward leg. -/
example (a : Family S) :
    ∃ d : RSTT.Grothendieck.Straightening.Comparison
      (RSTT.Grothendieck.Straightening.lift.map a.projection) (classify a),
      d.totalMap = (classified a).hom :=
  (classified a).realize (RSTT.Grothendieck.Straightening.compare a.projection a.cocartesian).fib

/-- The base can be any simplicial set. The fibered relative
Segal condition is inherited from the universal family. -/
example {B : SSet.{u+1}} (F : B ⟶ catInfinity.{u}) :
    (MorphismProperty.monomorphisms SSet.{u+1}).rlp
      (relativeHorizontalRestriction (coherentNerve.map (familyOf F).projection) Λ[2,1].ι) :=
  (universal_relative F).inner 0 1 (by decide) (by decide)

/-- Restrict the chosen lifts of the universal family in either order. -/
example {B : SSet.{u+1}} (F : B ⟶ catInfinity.{u}) (c : Coherent universal.{u}.projection) :
    recover_choices (familyOf F).cocartesian (pullChoices F c) =
      reindex (recovered_pullback (universal_square F)) (row_cocartesian universal.{u}.cocartesian)
        (recover_choices universal.{u}.cocartesian c) :=
  universal_recover F c

/-- The directed functor of a Cat∞ edge agrees with every genuine transport. -/
example {x y : catInfinity.{u} _⦋0⦌} (e : SSet.Edge x y) :
    ∃ g, (IntervalCorrespondence.ofEdge universal.{u}.projection
          (SSet.yonedaEquiv.symm e.edge)).IsAssociatedLeft g ∧
      AreEquivalentFunctors g
        (RSTT.Grothendieck.Straightening.lift.map (catInfinity.edgeToFunctor e)) := by
  obtain ⟨g,h⟩ := RSTT.Grothendieck.Straightening.exists_transport universal.{u}.cocartesian
    (SSet.yonedaEquiv.symm e.edge)
  exact ⟨g,h,universal_transport e h⟩

/-- Compare the two routes through the actual unstraightening functor
inside the original universe of the base. -/
example (F : RSTT.Grothendieck.Straightening.lift.obj S ⟶ catInfinity.{u}) (k : T ⟶ S) :
    ∃ f : MapOver (pullback.snd (output F) k)
        (output (RSTT.Grothendieck.Straightening.lift.map k ≫ F)),
      SimplicialMap.IsCategoricalEquivalence f.hom :=
  output_pullback F k
