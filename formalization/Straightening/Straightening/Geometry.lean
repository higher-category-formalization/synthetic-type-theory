import Straightening.Small

/-!
# Geometry of a chosen straightening

The base change law concerns actual pullback squares, including
those with a specified alternative presentation of the total space.
The functor over an edge is read directly from the diagram.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck.Straightening

open Construction Diagram

open LeanFormalizations.Quasicategories HigherToposTheory.PresentableFibrations

variable {S E D Y : SSet.{u}} {p : E ⟶ S} {q : Y ⟶ D}

/-- The two choices of straightening agree after a base change,
up to homotopy of diagrams. -/
theorem baseChange {a : Y ⟶ E} {b : D ⟶ S} (pb : IsPullback a q p b)
    (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q) :
    AreHomotopic (straighten q hq) (lift.map b ≫ straighten p hp) :=
  (classifies q hq).areHomotopic ((classifies p hp).of_isPullback pb)

theorem fiber (hp : IsCocartesianFibration p) (s : S _⦋0⦌) :
    ∃ f : (catInfinity.vertexEquiv ((straighten p hp).app (op ⦋0⦌) (ULift.up s))).1 ⟶
      pullback p (SSet.const s : Δ[0] ⟶ S), SimplicialMap.IsCategoricalEquivalence f :=
  (classifies p hp).exists_fiber_equivalence s

/-- Evaluate the chosen straightening of q at a point of the new
base and compare it directly to the original fiber of p. -/
theorem baseChangeFiber {a : Y ⟶ E} {b : D ⟶ S} (pb : IsPullback a q p b)
    (hq : IsCocartesianFibration q) (d : D _⦋0⦌) :
    ∃ f : (catInfinity.vertexEquiv ((straighten q hq).app (op ⦋0⦌) (ULift.up d))).1 ⟶
      pullback p (SSet.const (b.app (op ⦋0⦌) d) : Δ[0] ⟶ S),
        SimplicialMap.IsCategoricalEquivalence f := by
  obtain ⟨f, hf⟩ := fiber hq d
  have u := (IsPullback.of_hasPullback q (SSet.const d : Δ[0] ⟶ D)).paste_horiz pb
  rw [SSet.const_comp] at u
  exact ⟨f ≫ u.isoPullback.hom, .of_categoricalEquivalences _
    (categoricalEquivalences.comp_mem _ _ hf.categoricalEquivalences
      (categoricalEquivalences.of_isIso _))⟩

/-- Choose a transport functor witnessed by a cocartesian cylinder
on the original fibration. -/
theorem exists_transport (hp : IsCocartesianFibration p) (e : Δ[1] ⟶ S) :
    ∃ g, (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft g := by
  have : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).mp hp).1
  have (t : (Δ[0] : SSet.{u}) ⟶ S) : (pullback p t).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p t)
  exact (IntervalCorrespondence.ofEdge p e).exists_isAssociatedLeft
    ((isCocartesianFibration_iff_shared _).mpr (cocartesianFibrations_of_isPullback
      (IsPullback.of_hasPullback p e) ((isCocartesianFibration_iff_shared p).mp hp)))

/-- A single edge functor f read from the diagram compares to
every transport g on p. Endpoint equivalences can depend on g. -/
theorem action (hp : IsCocartesianFibration p) (e : Δ[1] ⟶ S) :
    ∃ (C D : SmallQuasicategory.{u}) (f : C.1 ⟶ D.1),
      classifierEdge (straighten p hp) e = catInfinityEdgeOf f ∧
        ∀ g, (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft g →
          AreEquivalentFunctors g f := by
  obtain ⟨C, D, f, hf⟩ : ∃ (C D : SmallQuasicategory.{u}) (f : C.1 ⟶ D.1),
      classifierEdge (straighten p hp) e = catInfinityEdgeOf f :=
    ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
  exact ⟨C, D, f, hf, fun _ hg ↦ (classifies p hp).areEquivalentFunctors e hg hf⟩

end RSTT.Grothendieck.Straightening
