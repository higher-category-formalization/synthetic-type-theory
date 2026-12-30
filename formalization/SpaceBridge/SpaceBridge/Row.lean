import DirectedUniverse.Left
import SpaceCompleteness.HCFP
import LeanFormalizations.CompleteSegalSpaces.RowZeroIsofibrations
import Reedy.Left

/-! The row of a Reedy left fibration, before any assumption on the base. -/
open CategoryTheory Limits Opposite SSet MorphismProperty
open LeanFormalizations.Quasicategories LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial


namespace RSTT.Simplicial.SpaceBridge
open Transfer Transfer.Reedy DirectedUniverse
universe u v
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

/-- Every left horn is a good weight. Take just the lifting test for the
vertical zero-boundary to obtain the lifting property on the zero row. -/
theorem rowLeft {E X : BisimplicialSet.{u}} {p : E ⟶ X}
    (h : IsReedyLeftFibration p) : leftFibrations (rowZero.map p) := by
  have v : ∀ n, Good p (horizontalInitialVertex n) := h.2
  have c : ∀ ⦃X Y Z : SSet.{u}⦄ (i : X ⟶ Y) (j : Y ⟶ Z), [Mono j] →
      Good p i → Good p (i ≫ j) → Good p j :=
    fun _ _ _ i j _ => good_cancel h.1 i j
  rintro _ _ _ ⟨i,hi⟩
  apply rowZero_hasLiftingProperty_of_relativeHorizontalRestriction
  obtain ⟨Q,e⟩ := good_llp p
  rw [e] at v c
  have a := LeftHorns.left Q.llp v c i hi
  rw [← e] at a
  exact a _ inferInstance

abbrev codes := rowZero.obj (obj Spaces.{u})
abbrev family := rowZero.map (map pointed.{u})

theorem family_left : leftFibrations family.{u} := rowLeft generic_left


end
end RSTT.Simplicial.SpaceBridge
