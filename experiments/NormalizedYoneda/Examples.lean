import NormalizedYoneda

/-! Choose the comparison before changing the base and the row before
choosing a presheaf. Read a whole family of transformations at the
identity via the final endpoint of the lifted prism. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories HigherToposTheory
open RSTT.NormalizedYoneda RSTT.Simplicial
open scoped Simplicial

universe u

example (A : SSet.{u}) [A.Quasicategory] :
    ∃ M : Comparison A,
      (∀ {S : SSet.{u+1}} (s : S ⟶ (W A).op), simplicialGeometricWeakEquivalences
        ((Over.pullback s).map ((overOpFunctor (W A)).map M.map)).left) ∧
      ∀ x : A _⦋0⦌, ∃ B : Row x, ∀ G : (RSTT.NaturalYoneda.small A).op ⟶ spaces.{u},
        simplicialGeometricWeakEquivalences (result M x G B) ∧
        ∀ {K : SSet.{u+1}} (q : K ⟶ diagramRightMappingSpace (printedYonedaPresheaf x) G),
          Nonempty (SSet.Homotopy
            ((q ≫ result M x G B) ≫ pullback.fst pointedSpacesProjection
              (SSet.const (X := Δ[0]) (G.app (op ⦋0⦌) (printedYonedaEvaluationVertex x))))
            (GrothPoint.terminalAt (printedYonedaPresheaf x) G (GrothPoint.identityPoint x) q)) := by
  obtain ⟨M, _, universal, rows⟩ := RSTT.NormalizedYoneda.yoneda A
  refine ⟨M, universal, ?_⟩
  intro x
  obtain ⟨⟨B⟩, test⟩ := rows x
  refine ⟨B, ?_⟩
  intro G
  obtain ⟨⟨h⟩, weak⟩ := test G B
  refine ⟨weak, ?_⟩
  intro K q
  obtain ⟨hq⟩ := KanHomotopyCategory.homotopy_precomp q h
  have endpoint := GrothPoint.family (printedYonedaPresheaf x) G (printedYonedaEvaluationVertex x)
    (GrothPoint.identityPoint x) (GrothPoint.identityPoint_over x) q
  rw [← Category.assoc] at endpoint
  rw [← endpoint]
  exact KanHomotopyCategory.homotopy_postcomp hq _
