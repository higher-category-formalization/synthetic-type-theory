import FreeSegal.Assignment
import FreeSegal.Constructors
import OpenReedy.Equations
import SegalParameter.Arity

/-!
# RS 5.5 through a realization at a declared type

The two sections are the images of the actual Foundation proofs.
The external Segal test applies to arbitrary Reedy fibrant inputs.
For a dependent declaration we give the corresponding restriction
test over the domain of the chosen parameters.
-/
namespace RSTT.Simplicial.Split.FreeSegal
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter
open Parameter.OpenCore
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open Descent Classifying Transfer.Reedy LeanFormalizations.CompleteSegalSpaces

variable {E : Double.{u}} (h : IsReedyFibrant (obj E))

def sections :
    (arrow (predicate h) (Free.restriction (reader h).coords (input h))).Value ×
      (arrow (Free.restriction (reader h).coords (input h)) (predicate h)).Value :=
  Free.interpreted (input h) (reader h).equations
    (constructors (reader h) (reader h).equations.toBasic)

theorem recover :
    sections h = directions (Γ := Free.Γ) (reader h).equations.toBasic Free.formation
      (input h) (constructors (reader h) (reader h).equations.toBasic)
      (beta_of_equations (reader h).equations) :=
  Free.recover (input h) (reader h).equations
    (constructors (reader h) (reader h).equations.toBasic)

/-- There is no premise about the existence of interpretations, the behavior
of constructors or the validity of a Segal-space certificate. -/
theorem segalSpace : Nonempty (predicate h).Value ↔ IsSegalSpace (obj E) :=
  Free.viaRealization (input h) (reader h).equations
    (constructors (reader h) (reader h).equations.toBasic) (assigned h)

theorem atOccurrence {L : Profile} (M : Open.Model.{u} L)
    {i : Nat} {R : Arity sig} {Δ : Context (language L)} {W : Double.{u}}
    (e : L[i]? = some R) (f : Classifying.Arrow Δ (Declaration.context M.valid e))
    (g : Double.Hom W (M.coords.obj Δ)) :
    let A := Family.pull (M.coords.assign M.valid e) (Double.Hom.comp (M.basic.eval f) g)
    let d := (Declaration.application M.valid e f).ok
    Nonempty (OpenCore.family (Γ := Δ) (D := M.coords) (Segal.segalForm d) g).Value ↔
      Triv (Fibers.total (Restriction.morphism horn₂₁InSimplex A.d.p A.name)) :=
  OpenCore.atOccurrence M.basic M.valid e f g (constructors M M.basic)
    (beta_of_equations M.equations)

end
end RSTT.Simplicial.Split.FreeSegal
