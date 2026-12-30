import RezkGeometry.Logic
import RezkGeometry.Presentation
import FreeSegal.Comparison

/-! The Rezk predicate at any Reedy fibrant object. -/
namespace RSTT.Simplicial.Split.Classified
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open RSTT.RezkComparison RSTT.RezkComparison.Fillers
open Pasting External
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000
set_option maxRecDepth 4096
variable {X W V : Double.{u}} (h : IsReedyFibrant (obj X))

open Internal
open Presentation

abbrev unfoldFields :=
  (Telescope.associated (ys h).forget (overY h).forget).trans
    (Telescope.associated (lines h).forget (choices h).forget)

def comparison : Comparison (overX h).projection (Pasting.Finite.source X) where
  source := (unfoldFields h).trans (iso h)
  target := objectIso h
  comm z := by
    have e : (Pasting.Finite.source X).comp (classify h) =
        (generic h).x.comp (choices h).projection := by
      have q := Pasting.Finite.source_at (X := X) (classify h)
      have k := classify_at h (Hom.id _)
      exact q.trans ((congrArg (fun s => src (Pasting.Finite.Data.e s)) k).trans
        (congrArg (fun f => Hom.comp f (choices h).projection) (generic h).left))
    exact (Hom.at e ((unfoldFields h).hom.app z)).symm

def edgeComparison : Comparison (choices h).projection (Pasting.Finite.edge X) where
  source := iso h
  target := lineIso h
  comm z := by
    have e : (Pasting.Finite.edge X).comp (classify h) =
        (toPower h).comp (choices h).projection := by
      apply uncurry_inj
      refine (Pasting.Finite.edge_at (classify h)).trans ?_
      exact (congrArg Pasting.Finite.Data.e (classify_at h (.id _))).trans
        (power_at h (choices h).projection).symm
    exact (Hom.at e z).symm


theorem completeness (s : IsSegalSpace (obj X)) :
    Valid h (Fillers.criterion Free.X) ↔ IsRezkComplete (obj X) :=
  (criterion_test h).trans ((rectangleTest _).symm.trans
    ((comparison h).test.trans ((rectangleTest _).trans (Pasting.Finite.source_iff s))))


end
end RSTT.Simplicial.Split.Classified
