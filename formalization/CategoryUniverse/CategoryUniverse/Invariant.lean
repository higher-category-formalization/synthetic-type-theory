import HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase
import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence

/-!
# Transporting the cocartesian condition over the fixed base

The categorical equivalence is a map of the total simplicial sets.
No preservation hypothesis on the edges is needed. Both directions of
the edge criterion concern the given map over the base.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

universe u
namespace RSTT.CategoryUniverse

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}

/-- The result over an arbitrary simplicial base, using the categorical
fibration condition on the source display. -/
theorem cocartesian_transfer (hp : categoricalFibrations p)
    (hq : IsCocartesianFibration q) (f : X ⟶ Y) (w : f ≫ q = p)
    (hf : categoricalEquivalences f) :
    IsCocartesianFibration p ∧
      ∀ e : Δ[1] ⟶ X, IsCocartesianEdge p e ↔ IsCocartesianEdge q (e ≫ f) := by
  have hq' := (categoricalFibrations_op_iff q).mp
    (IsCartesianFibration.categoricalFibrations_of_arbitrary_base hq)
  subst p
  exact ⟨(CartesianIntervalCorrespondence.isCocartesianFibration_iff_of_equivalence_over
      f q hq' hp hf).mpr hq,
    CartesianIntervalCorrespondence.isCocartesianEdge_iff_of_equivalence_over f q hq' hp hf⟩

variable [S.Quasicategory]

/-- Over a quasicategory, the isofibration test suffices. -/
theorem cocartesian_of_equivalence (hp : quasicategoryIsofibrations p)
    (hq : IsCocartesianFibration q) (f : X ⟶ Y) (w : f ≫ q = p)
    (hf : categoricalEquivalences f) : IsCocartesianFibration p :=
  (cocartesian_transfer (categoricalFibrations_of_quasicategoryIsofibrations hp) hq f w hf).1

theorem cocartesian_edge_iff_of_equivalence (hp : quasicategoryIsofibrations p)
    (hq : IsCocartesianFibration q) (f : X ⟶ Y) (w : f ≫ q = p)
    (hf : categoricalEquivalences f) (e : Δ[1] ⟶ X) :
    IsCocartesianEdge p e ↔ IsCocartesianEdge q (e ≫ f) :=
  (cocartesian_transfer (categoricalFibrations_of_quasicategoryIsofibrations hp) hq f w hf).2 e

end RSTT.CategoryUniverse
