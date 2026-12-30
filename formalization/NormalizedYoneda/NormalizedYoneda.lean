import NormalizedYoneda.Detection

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories HigherToposTheory
open scoped Simplicial
namespace RSTT.NormalizedYoneda
open TwistedTransfer RSTT.Simplicial
universe u

/-- A single normalized comparison over the product. The weak equivalence
on each test space is presented by the actual identity evaluation, up to
a simplicial homotopy in the strict fiber. -/
theorem yoneda (A : SSet.{u}) [A.Quasicategory] :
    ∃ M : Comparison A, HasSimplicialHomotopyInverseOver M.map ∧
      SpaceBridge.Universal ((overOpFunctor (W A)).map M.map) ∧
      ∀ x : A _⦋0⦌, Nonempty (Row x) ∧
        ∀ (G : (NaturalYoneda.small A).op ⟶ spaces.{u}) (B : Row x),
          Nonempty (SSet.Homotopy (result M x G B) (GrothPoint.yoneda x G)) ∧
          simplicialGeometricWeakEquivalences (result M x G B) := by
  obtain ⟨M⟩ := exists_comparison A
  exact ⟨M,M.equivalence,M.universal,fun x =>
    ⟨row_exists x,fun G B => ⟨atIdentity M x G B,atIdentity_weak M x G B⟩⟩⟩

end RSTT.NormalizedYoneda
