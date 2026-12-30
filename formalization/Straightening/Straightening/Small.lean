import OppositeCode
import HigherToposTheory.Chapter3.BicartesianDualClassification
import HigherToposTheory.Chapter5.CocartesianClassifyingFunctors
import HigherToposTheory.Chapter3.CartesianStrongInverse

/-!
# Straightening a small cocartesian fibration

The comparison remembers both maps in the marked slice, with their
homotopies over the base. The dual presentation puts exactly the
cocartesian edges of the original projection in the marking.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck.Straightening

open Construction Diagram

section Comparison

variable {B X : SSet.{u+1}} {p : X ⟶ B} {F : B ⟶ catInfinity.{u}}

/-- The naturally marked opposite of a cocartesian fibration. -/
abbrev source (p : X ⟶ B) (h : IsCocartesianFibration p) : MarkedSSetOver B.op :=
  MarkedSSetOver.mk (MarkedSSet.natural (opFunctor.map p) h) (opFunctor.map p)

/-- Compare the input with the actual `Diagram.grothendieck` projection.
Both triangles are strong homotopies in the marked slice over Bᵒᵖ. -/
structure Comparison (p : X ⟶ B) (F : B ⟶ catInfinity.{u}) where
  fib : IsCocartesianFibration p
  toDiagram : source p fib ⟶ marked (code F)
  fromDiagram : marked (code F) ⟶ source p fib
  onSource : MarkedSSet.StronglyHomotopic (toDiagram ≫ fromDiagram) (𝟙 _)
  onDiagram : MarkedSSet.StronglyHomotopic (fromDiagram ≫ toDiagram) (𝟙 _)

theorem Comparison.forward (c : Comparison p F) :
    MarkedSSet.IsCartesianEquivalence c.toDiagram :=
  MarkedSSet.isCartesianEquivalence_of_strongInverse _ _ c.onSource c.onDiagram

theorem Comparison.backward (c : Comparison p F) :
    MarkedSSet.IsCartesianEquivalence c.fromDiagram :=
  MarkedSSet.isCartesianEquivalence_of_strongInverse _ _ c.onDiagram c.onSource

theorem comparison_iff :
    Nonempty (Comparison p F) ↔
      IsCartesianClassifiedBy (opFunctor.map p) (code F) := by
  rw [classified_iff]
  constructor
  · rintro ⟨c⟩
    exact ⟨c.fib, c.toDiagram, c.forward⟩
  · rintro ⟨hp, f, hf⟩
    obtain ⟨r, h, k⟩ := MarkedSSet.exists_strongInverse_of_isCartesianEquivalence
      (p := opFunctor.map p) hp (cartesian (code F)) hf
    exact ⟨⟨hp, f, r, h, k⟩⟩

theorem roundTrip (F : B ⟶ catInfinity.{u}) :
    Nonempty (Comparison (grothendieck F) F) :=
  comparison_iff.mpr (classifier F)

end Comparison

section Small

variable {S E : SSet.{u}} {p : E ⟶ S}

abbrev lift := SSet.uliftFunctor.{u+1,u}

/-- At a lifted base the two ways of forming the dual code agree. -/
theorem code_lift (F : lift.obj S ⟶ catInfinity.{u}) :
    code F = oppositeClassifier (S := S) F := rfl

theorem small_iff (hp : IsCocartesianFibration p)
    (F : lift.obj S ⟶ catInfinity.{u}) :
    Nonempty (Comparison (lift.map p) F) ↔ ClassifiesCocartesianFibration p F := by
  rw [comparison_iff]
  have eq := BicartesianDualClassification.classifiesCartesianFibration_iff_isCartesianClassifiedBy
    (p := opFunctor.map p) (χ := oppositeClassifier (S := S) F)
  exact ⟨fun h ↦ ⟨hp, eq.mpr ⟨hp, h⟩⟩, fun h ↦ (eq.mp h.2).2⟩

/-- No quasicategory or nonemptiness hypothesis on the base is needed. -/
theorem exists_comparison (hp : IsCocartesianFibration p) :
    ∃ F : lift.obj S ⟶ catInfinity.{u}, Nonempty (Comparison (lift.map p) F) := by
  obtain ⟨F, hF⟩ := exists_classifiesCocartesianFibration hp
  exact ⟨F, (small_iff hp F).mpr hF⟩

/-- A choice of one straightening, without a functorial choice of inverses. -/
def straighten (p : E ⟶ S) (hp : IsCocartesianFibration p) :
    lift.obj S ⟶ catInfinity.{u} :=
  (exists_comparison hp).choose

def compare (p : E ⟶ S) (hp : IsCocartesianFibration p) :
    Comparison (lift.map p) (straighten p hp) :=
  Classical.choice (exists_comparison hp).choose_spec

theorem classifies (p : E ⟶ S) (hp : IsCocartesianFibration p) :
    ClassifiesCocartesianFibration p (straighten p hp) :=
  (small_iff hp _).mp ⟨compare p hp⟩

theorem homotopic_iff (hp : IsCocartesianFibration p)
    (F : lift.obj S ⟶ catInfinity.{u}) :
    AreHomotopic (straighten p hp) F ↔ Nonempty (Comparison (lift.map p) F) := by
  rw [small_iff hp F]
  exact ⟨(classifies p hp).of_areHomotopic, (classifies p hp).areHomotopic⟩

end Small

end RSTT.Grothendieck.Straightening
