import MRskTransfer

/-!
Use the public HCFP result with no syntax, derivation, model, or choice
of presentation in the signature. Postcomposition tests reuse in a
larger diagram with any codomain.
-/
open CategoryTheory LeanFormalizations.CompleteSegalSpaces
open LeanFormalizations.CompleteSegalSpaces.YonedaArrowComparison

namespace MRskConsumer
universe u

variable {X : BisimplicialSet.{u}} (h : IsReedyFibrant X) (a : Vertex X)

theorem identity : MRsk.Pinned.idHom h a = constantArrowPoint X a :=
  MRsk.Pinned.idHom_eq h a

theorem postcompose {Z : BisimplicialSet.{u}} (g : arrows X a ⟶ Z) :
    MRsk.Pinned.idHom h a ≫ g = constantArrowPoint X a ≫ g :=
  congrArg (· ≫ g) (identity h a)

end MRskConsumer
