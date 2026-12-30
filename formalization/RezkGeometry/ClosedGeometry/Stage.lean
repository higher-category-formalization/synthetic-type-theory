import ClosedGeometry.Diagrams
import FreeSegal.Comparison

/-! Apply the actual interpretation of the two proofs in RS 5.5
before passing to the external horn restriction. -/
namespace RSTT.Simplicial.Split.ClosedGeometry
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem atStage {L : Profile} (M : Open.Model.{u} L)
    {Γ : Classifying.Context (language L)}
    {A : Ty sig Γ.n Γ.m} (t : IsType Γ.base Γ.tel A)
    (g : Hom terminal (M.coords.obj Γ)) :
    let Y := OpenCore.family (Γ:=Γ) (D:=M.coords) t g
    Nonempty (OpenCore.family (Γ:=Γ) (D:=M.coords) (segalForm t) g).Value ↔
      IsSegalSpace (obj Y.total) :=
  (OpenCore.comparison (Γ:=Γ) M.basic t g (FreeSegal.constructors M M.basic)
    (OpenCore.beta_of_equations M.equations)).trans (segal _)

end
end RSTT.Simplicial.Split.ClosedGeometry
