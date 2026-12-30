import ReedyModel.Parameter.Covariance
import ReedyModel.Parameter.MapPaths

/-!
# Stagewise covariance and paths between covariance witnesses

The initial point is retained in the base of the actual lift family.
The comparison at a stage uses product with the stage, with no point
or fibrancy condition on it.
-/
namespace RSTT.Simplicial.Split.Parameter.Covariance
open Transfer Double Families Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open Pasting
universe u
variable {X E W : Double.{u}} {p : Hom E X} (h : IsReedyFibrant (obj X)) (hp : Fib p)

theorem localProp : LocalProp (predicate h hp) :=
  LocalProp.pi (starts h hp) _ (LocalProp.contraction (liftFamily h hp))

theorem pathAt (g : Hom W terminal.{u}) (s t : ((predicate h hp).pull g).Value) :
    Nonempty (TypeOver.identity ((predicate h hp).pull g) s t).Value :=
  LocalProp.path (LocalProp.pre (localProp h hp) g) s t

theorem atStage (g : Hom W terminal.{u}) :
    Nonempty ((predicate h hp).pull g).Value ↔ Triv (tensor (.id W) (Extension.display Lower.i p)) := by
  have a := probesPi (starts h hp) _ (probesContract (liftFamily h hp)) (Stages.root g)
  refine a.trans ?_
  unfold liftFamily
  rw [Lift.computes]
  exact (rectangleTest _).symm.trans
    ((Stages.compare W (Telescope.baseComparison (Extension.display Lower.i p)
      (parameter h hp))).test.trans (rectangleTest _))

end RSTT.Simplicial.Split.Parameter.Covariance
