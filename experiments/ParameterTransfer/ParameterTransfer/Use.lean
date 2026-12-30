import ReedyModel.Parameter.Scheme

open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Reedy
open RSTT.Simplicial.Split.Parameter LeanFormalizations.CompleteSegalSpaces

universe u
variable {E : Double.{u}} (h : IsReedyFibrant (obj E))

example (c : (Pasting.isSegal h).Value) : IsSegalSpace (obj E) :=
  (Passage.Source.transfer55 h).mp ⟨c⟩

example (k : IsSegalSpace (obj E)) : Nonempty (Pasting.isSegal h).Value :=
  (Passage.Source.transfer55 h).mpr k
