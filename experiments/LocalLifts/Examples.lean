import LocalLifts

open CategoryTheory Limits SSet HigherToposTheory
open RSTT.Grothendieck Dual Dual.LocalLifts
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial

universe u

/-- For a single dual request an actual cylinder contracts the witness
space, without a cocartesian fibration hypothesis. -/
example {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p]
    (r : Request (opFunctor.map p) Δ[0]) (w : Witness r) :
    (space r).KanComplex ∧ HasSimplicialHomotopyInverse (terminal.from (space r)) := by
  have := oppositeInner p
  exact point_contractible r ((vertices r).symm w)

/-- For the Grothendieck construction any prescribed boundary of
simultaneous choices extends, including a pair of choices in degree one. -/
example {B : SSet.{u+1}} (b : Construction.Code B) (n : ℕ)
    (f : (∂Δ[n] : SSet.{u+1}) ⟶ choices (Construction.dual b)) :
    ∃ g : Δ[n] ⟶ choices (Construction.dual b), (boundary n).ι ≫ g = f :=
  relative _ (display_trivial (Construction.cartesian b) _) _ f

/-- Identify the precise obstruction to promoting pointwise choices
to a trivial fibration over all requests. -/
example {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] (h : Pointwise p) :
    trivialKanFibrations (project (opFunctor.map p)) ↔ Closed p :=
  (localLift_criterion p).trans h.iff_closed
