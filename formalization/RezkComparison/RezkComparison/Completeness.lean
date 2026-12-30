import RezkComparison.Lifting
import LeanFormalizations.CompleteSegalSpaces.CompleteSegalCotensor

/-! For a Segal space, the finite source test and the HCFP coherent
isomorphism test agree. Both tests are on the actual simplicial sets
of diagrams, including simplices of positive vertical dimension. -/
open CategoryTheory CategoryTheory.Limits Opposite SSet
open LeanFormalizations.Quasicategories LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RSTT.RezkComparison
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

def FiniteComplete (W : BisimplicialSet.{u}) :=
  SSet.modelCategoryQuillen.I.rlp (horizontalRestriction W Weight.source)

theorem a24 {W : BisimplicialSet.{u}} (hs : IsSegalSpace W) :
    FiniteComplete W ↔ IsRezkComplete W := by
  unfold FiniteComplete IsRezkComplete
  rw [← SSet.rlp_monomorphisms]
  have e {A B : SSet.{u}} (j : A ⟶ B) [Mono j] :
      HasLiftingProperty j (horizontalRestriction W Weight.source) ↔
      HasLiftingProperty j (horizontalRestriction W SSet.coherentIso.sourceInclusion) := by
    rw [horizontalRestriction_hasLiftingProperty_iff_transpose W Weight.source,
      horizontalRestriction_hasLiftingProperty_iff_transpose W coherentIso.sourceInclusion]
    let _ : SSet.Quasicategory (horizontalWeightedLimit (transposeSimplicialSpace W) A) :=
      quasicategory_transposeHorizontalWeightedLimit_of_isSegalSpace hs A
    let _ := innerFibration_transposeHorizontalRestriction_of_isSegalSpace hs j
    exact Weight.lift_iff (horizontalRestriction (transposeSimplicialSpace W) j)
  exact ⟨fun h _ _ j hj => (e j).mp (h j hj), fun h _ _ j hj => (e j).mpr (h j hj)⟩

end
end RSTT.RezkComparison
