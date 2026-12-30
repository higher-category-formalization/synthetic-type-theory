import ClosedGeometry.Exponents

open RSTT RSTT.Simplicial RSTT.Ordinary RSTT.Simplicial.Split
open Transfer Transfer.Double Parameter Reedy LeanFormalizations.CompleteSegalSpaces
open RSTT.RezkComparison.Internal Classified

noncomputable section
universe u
variable {E : Double.{u}} (w : IsReedyFibrant (obj E)) {A : Ty sig 0 0}
   (t : IsType B .nil A) {I : Cube sig} (K : Shape I)

example : Nonempty (interpretation w (rezkForm t)).Value ↔
    IsCompleteSegalSpaceSpec (obj (interpretation w t).total) :=
  ClosedGeometry.closed_rezk w t

example (r : IsCompleteSegalSpaceSpec (obj E)) :
    IsCompleteSegalSpaceSpec (obj (Double.power (interpretation w t).total E)) :=
  ClosedGeometry.ordinaryPower w t r

include w in
example (r : IsCompleteSegalSpaceSpec (obj E)) :
    IsCompleteSegalSpaceSpec (obj (Double.power (horiz (shape K)) E)) :=
  ClosedGeometry.shapePower w K r

example (D : TypeOver terminal.{u}) :
    Double.Equiv (diagrams D K).total (Double.power (horiz (shape K)) D.total) :=
  ClosedGeometry.identify D K

example (D U : TypeOver terminal.{u}) :
    Double.Equiv (arrow D U).total (Double.power D.total U.total) :=
  ClosedGeometry.Pi.exponential D U
end
