import ReedyYoneda.Transfer

/-! Evaluate in the same strict fiber as HCFP, with weak equivalences
in the Quillen model structure on simplicial sets. -/
open CategoryTheory LeanFormalizations.Quasicategories HigherToposTheory
open LeanFormalizations.CompleteSegalSpaces
open LeanFormalizations.CompleteSegalSpaces.YonedaArrowComparison

namespace RSTT.Simplicial.Split.External.Native
universe u
variable {E X : BisimplicialSet.{u}} {p : E ⟶ X}

theorem arrowWeak (hx : IsReedyFibrant X) (hp : IsReedyLeftFibration p) (a : Vertex X) :
    simplicialGeometricWeakEquivalences (arrowEvaluation p a) :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mpr
    (arrow hx hp a)

theorem yonedaWeak (hx : IsCompleteSegalSpaceSpec X) (hp : IsReedyLeftFibration p)
    (a : Vertex X) : simplicialGeometricWeakEquivalences (covariantYonedaEvaluation p a) :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mpr
    (yoneda hx hp a)

end RSTT.Simplicial.Split.External.Native
