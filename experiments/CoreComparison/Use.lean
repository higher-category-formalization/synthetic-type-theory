import CoreComparison

/-! A client can choose the default resolution without specifying
a lift to a coherent nerve or an inverse on equivalence cores. -/
open CategoryTheory HigherToposTheory
open LeanFormalizations.CompleteSegalSpaces
open RSTT.Simplicial RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Reedy
open DirectedUniverse.Modal DirectedUniverse.Modal.Resolved
open RSTT.FlatComparison

universe u

example (X : Double.{u}) (h : IsCompleteSegalSpaceSpec (obj X)) :
    ∃ (e : Double.Hom (resolve X).total X)
      (k : rowZero.obj (obj (resolve X).total) ⟶ SSet.equivalenceCoreFunctor.obj (rowZero.obj (obj X))),
      e.comp (resolve X).unit = OpenCodes.Geometry.forget X ∧
      k ≫ (SSet.equivalenceCore (rowZero.obj (obj X))).ι = rowZero.map (map e) ∧
      simplicialGeometricWeakEquivalences k :=
  ResolvedCore.exists_counit (resolve X) h
